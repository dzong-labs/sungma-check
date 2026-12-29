---
title: Check service assume-guarantee
type: note
summary: The guarantees the Check service owes its callers, the assumptions each rests on, and the edge cases that test each statement.
status: evolving
---

# Check service assume-guarantee

The Check service takes a question over REST or gRPC, authorizes the caller, and answers with what the [Check library](check-assume-guarantee.md) gives. The library evaluates the question and records its event. The service finds out who the caller and the subject are, refuses a request it can't answer, and records the refusal.

The service rests on [the library's guarantees](check-assume-guarantee.md#guarantees), and the result it returns is the library's, so what they say of a result holds for the service's callers. They aren't repeated here. The two documents share one run of G, A and E numbers, and each number is in one of them. Words follow [Sungma's glossary](https://github.com/dzong-labs/Sungma/tree/main/docs/glossary).

This says what the service must do.

## Model

The symbols and the words of [the library's model](check-assume-guarantee.md#model) carry over, *caller* excepted.

- A *caller* is the service that sends the request to the Check service. A person asks through a service, and is then the subject and not the caller.
- A *request* is a question sent to the service, with a token for the caller and one for the subject. These tokens name identities. A *revision token* names a revision, and is another thing.
- A *checker* of a relation is a member of that relation's `checker` subjectset. For the relation `r` of namespace `N`, that is `sungma.check:N/r#checker`. By [Sungma's authorization spec](https://github.com/dzong-labs/Sungma/blob/main/docs/specs/sungma-authorization.md), a caller is one when a fact names it, itself or through a group, for the relation or for the whole of `N`, and no `excluded` fact names it for the relation, for `N` or for all of Check.
- The *filter* stands in front of the service's handlers. It authorizes the caller, by a call to the library that asks whether the caller is a checker of the relation in the question. That call is one check, and the caller's question is another.
- A *refusal* is what the caller gets when the service ends a request before there is a result. It isn't a result, and it has an event of its own (G19).

## Guarantees

These are the same for every implementation.

G12. **Authorizes the caller.** The service evaluates a question only for a caller it has authorized: for a question about `N:o#r`, one that is in the closure of `sungma.check:N/r#checker`. Whether it is, is a question of its own, which the filter puts to the library. The library authorizes nobody, so that question is evaluated without authorizing the caller again. A caller is made a checker of one relation or of one namespace at a time. Nothing in Sungma writes a fact that would make it one of everything.
- `R` comes first ([G4](check-assume-guarantee.md#guarantees)). When the latest can't be read, or the floor is ahead of it, the caller gets the error of G4, and neither question is evaluated. Otherwise both are evaluated at that one `R`, from one view, so nobody gets a verdict at or after the revision that ended their membership in `checker`, whether a `checker` fact was retired or an `excluded` one written. When the write that ended it was acknowledged before the first of the two checks started, the caller is refused, whatever floor it sends (G4).
- A fact that makes a caller a checker of one relation is about that relation, not its name. The membership doesn't pass from a retired relation to a later one of the same name, so `N/r` stands for the relation of that name live at `R`, told apart by its epoch. When none is live, it has no checkers. An `excluded` fact on a retired relation doesn't pass on either. A checker of a whole namespace is a checker of every relation live in it at `R` that no `excluded` fact names it for, a later one of the same name included. A namespace created again after it was retired has none of the old one's checkers, and none of its excluded callers.
- Only member lets the caller through. Not member and an error both refuse, and the refusal is the same for both and whether or not the names exist.
- A question that breaks the grammar or a length limit is refused before that, and the caller may be told why. A name with no live relation isn't a fault of that kind.

Rests on [A1](check-assume-guarantee.md#assumptions), on [A5](check-assume-guarantee.md#assumptions) for how soon a former checker is refused, on A6 for who the caller is, and on A10 for a fact on a namespace, or on all of Check, reaching a relation.

G15. **Knows the caller.** The caller is the identity its token names, never one that the request states. A request without a valid caller token is refused before anything else in it is looked at. A caller token is one that was issued to the caller itself. One that it holds for somebody else is good only as a subject token, and is refused as a caller token. Otherwise a service could act as any person who came to it, ask about every relation that person is a checker of, and the event would name the wrong caller. The service gives this identity to the library as the caller of both checks, so the event of each names it and not the Check service. Rests on A6.

G16. **Knows the subject.** The subject is the identity that a second token names, the subject's own, and never one that the request states. So a caller can ask only about somebody whose token it holds. One that asks about itself sends its own token as both, which is the only case of one token for two parts. A question without a valid subject token is refused. The library takes a subject of any kind, but a subjectset or a resource member has no token, so only Sungma's own services can ask about one. Rests on A6.

G18. **Keeps tokens to itself.** No key, and no token that a request presents as one, appears in a result, a refusal, an event or a log. An event names the caller and the subject by identity. Rests on no assumption.

G19. **Records refusals.** Refusals are recorded too, as results are ([G10](check-assume-guarantee.md#guarantees)):
- **From a known caller,** each has an event that says who the caller was, what it asked and why it was refused. It takes the process's next number, as G10 says of the others. When the question broke the grammar or a size limit, or the subject token wasn't valid, the event says only that, and holds nothing of what was sent.
- **Without a valid caller token,** each has an event too, since an attempt to get in is what someone watching for attacks needs to see. It says when, from what network address, and what was wrong with the token: none, badly signed, expired, meant for another service, or held for somebody else (G15). The address is the one that the deployment's own edge saw, never one that the request states. When the issuer did sign the token, the event names the identity in it and, where that is another, the service it was issued to. It holds nothing else of what was sent.
- **Those events are kept apart** from the rest, with room and numbers of their own, so a flood of them can't keep a verdict from being recorded. When they come faster than they can be recorded, the ones left out are counted by cause and address, for a limited number of addresses, and the rest by cause alone. An event gives the counts at a set interval, so a flood shows as one. A process that stops loses at most the counts of one interval.
- If a refusal can't be recorded, the request is refused all the same.

Rests on [A4](check-assume-guarantee.md#assumptions).

G20. **Keeps names from other callers.** Member shows that a relation exists, and an error can show that something is stored under the name ([G11](check-assume-guarantee.md#guarantees)). Only a checker of the relation gets that far (G12). A name with no live relation has no checkers, so the service refuses that question, whether or not Sungma has a record of the name. Rests on no assumption.

G21. **Bounded requests.** A request past a size limit is refused before it is evaluated. What one evaluation may cost is [G17](check-assume-guarantee.md#guarantees). Rests on no assumption.

## Assumptions

The service rests on [the library's assumptions](check-assume-guarantee.md#assumptions) too, and they are stated there: A1, A3 to A5, A7 and A8. *Trusted* means the same here: the service cannot see it fail.

A6, A9 and A10 are about what stands around the service. A deployment has to be shown to meet them.

A6. **A valid token names who it was issued to.** A token is valid when it was signed by the one issuer the service trusts, was meant for the service, and hasn't expired. The issuer gives a token only to the identity it names, or to someone acting for it, and the token shows which, and each identity belongs to one person or service for good. Trusted. A stolen token is valid until it expires, and the service can't tell.

A9. **Private connections to the service.** What passes between a caller and the service, and between the service and the event store, can't be read or changed on the way, and each side knows it has reached the right one. Trusted.

A10. **Every relation is linked to its namespace.** From the write that introduces a relation, the view holds a `parent` fact from its `sungma.check` resource to its namespace's, and one from there to all of Check. The view gives `sungma.check` the rewrites that Sungma's authorization spec gives it, and holds no `checker` fact on all of Check. Write stores all of this, and no caller can change it. Trusted. Without a link, a caller excluded from a whole namespace could still be a checker of one relation in it.

| Guarantee | Rests on |
| --- | --- |
| G12 | A1, A5, A6, A10 |
| G15 | A6 |
| G16 | A6 |
| G18 | none |
| G19 | A4 |
| G20 | none |
| G21 | none |

## Security

What somebody might try against the service, and which statement stops it. When in doubt, the service refuses or returns the library's error, and never answers member. What somebody might try against the evaluation or the stores is in [the library's document](check-assume-guarantee.md#security).

| Attempt | Stopped by |
| --- | --- |
| Call the service without being known to it | G15 |
| Claim to be another service, or use a token held for somebody else as one's own | G15, A6 |
| Ask about a relation without being one of its checkers | G12 |
| Keep asking after being taken out of `checker`, or excluded | G12: membership is evaluated for every question, at the latest revision |
| Ask about somebody who never came to the caller | G16 |
| Reach a set whose relation one isn't a checker of, by pointing a fact of one's own at it | G16: only for somebody whose token one holds |
| Learn which names exist | G20, and the one refusal of G12 |
| Wear the service out with an oversized request | G21 |
| Act without leaving a trace, or try one relation after another | G19: refusals are recorded too |
| Fill the event store without a token, so that no verdict can be recorded | G19: those events are kept apart |
| Try to get in without a valid token, unseen | G19: each attempt has an event, or is counted in one |
| Collect tokens from logs or events | G18, for those that were sent as tokens |
| Listen in, or change an answer on the way | A9 |

What the service doesn't stop, besides [what the library doesn't](check-assume-guarantee.md#security):

- **A stolen token,** until it expires.
- **The wrong caller made a checker.** The service goes by the facts, and Write decides who may write them.
- **Many requests at once.** G17 and G21 bound each one only as far as they say. How many a caller may send is for the service to limit, and is an open question.
- **A token put where a name or an id belongs.** When it fits the grammar, it is recorded as part of the question.

## Proofs and tests

- **The filter is a small piece in front of the library.** It asks the library whether the caller is a checker, and lets the question through only when the verdict is member (G12). What the library's verdicts mean is proved apart from it, as [the library's document](check-assume-guarantee.md#proofs-and-tests) says.

## Edge cases

The relations are those of [the library's edge cases](check-assume-guarantee.md#edge-cases).

### The relation asked about

E42. **A checker of one relation.** The billing service is in `sungma.check:invoice/viewer#checker` and in no other. It gets answers about `invoice:7#viewer`, and is refused on `invoice:7#payer` and `file:x#viewer`. Tests G12.

E31. **No longer a checker.** Mallory's service is in `sungma.check:file/viewer#checker` until 101, when that fact is retired. At 102 bob is added. If its membership were evaluated at 100 and the question at 102, it would learn something written after it stopped being a checker. Both are evaluated at one `R` from one view, so it is answered at 100 or refused. Tests G12.

E48. **Nobody is a checker of a relation that isn't live.** Of the two questions in [E9](check-assume-guarantee.md#nothing-there), one names a retired relation and the other a name Sungma has no record of. The service evaluates neither: the relation has no checkers, so both are refused, and the event is a refusal's. Tests G12, G19, G20.

E47. **A refused request.** The billing service asks about one relation after another and is refused on each. Each refusal has an event that names the service and what it asked about. Tests G19.

E49. **An excluded caller.** The billing service is a checker of all of `invoice`, through a group it's in. An `excluded` fact names it for `invoice/payer`. It gets answers about `invoice:7#viewer`, and is refused on `invoice:7#payer`. With the fact on `invoice`, or on all of Check, it is refused on both. Tests G12.

### Tokens

E41. **No caller token.** The request is refused, and nothing is evaluated. The same for one that has expired, one meant for another service, and one signed by another issuer. A header that names a caller changes nothing. Each has an event with its address and what was wrong. The expired one names the identity in it, since the issuer signed it, and the one signed by another issuer doesn't. A million at once are partly counted, and verdicts go on being recorded. Tests G15, G19.

E45. **Somebody else's token as one's own.** The billing service holds bob's token, and sends it both as the caller token and as the subject token. It is refused: the token shows that it was issued to billing for bob, so it isn't bob who is calling. The event names both, bob and billing, or it would look as if bob had tried. Tests G15, G19.

E43. **A name instead of a token.** A caller that is a checker of `file/viewer` asks about `file:x#viewer`, names bob and sends no token of his. It is refused, whether or not bob is a member. Tests G16.

E44. **A way round `checker`.** The billing service isn't a checker of `team/member`. It writes `file:mine#viewer@team:payroll#member`, and asks about `file:mine#viewer`, whose relation it is a checker of. It can ask only about people whose tokens it holds, so it can't go through a list of names. Tests G16.

## Non-guarantees

[The library's non-guarantees](check-assume-guarantee.md#non-guarantees) hold for the service too.

- Not that whoever sends a token is the one it was issued to (A6).

## Open questions

- **How other services evaluate.** Write and Read guard their work with questions on Sungma's own relations, and the service answers no caller about those. They need a way to evaluate without it, such as the library or a private route.
- **Guarding a read of the past.** Sungma's authorization spec authorizes a read at the snapshot it reads. The proposal is to authorize at the latest, so someone who has lost access can't read history.
- **An event for the caller's membership.** Whether evaluating that leaves an event of its own, apart from the one for the question or the refusal.
- **How a token shows whether it is the caller's own.** In the standard form of a JWT access token (RFC 9068), `client_id` names the client a token was issued to, and `sub` names the client itself when nobody else is involved. A caller token would then be one where both name the same client. That depends on what the issuer puts in them.
- **When the caller's membership can't be settled.** A failed read while evaluating it refuses the caller, and the refusal doesn't say to retry, though a retry might let them through. So does a check that couldn't be recorded: while the event store is down, every caller is refused. The same happens to a caller made a checker after `R`. Saying to retry would help that caller, but would tell apart refusals that G12 keeps the same.
- **Asking about somebody who isn't there.** A job that runs at night has no token of bob's, so it can't ask about him (G16). It may need a separate operation, with checkers of its own.
- **How many requests a caller may send.** A limit is a guarantee of the service, and depends on the protocol it speaks: how a caller is told to slow down, and what counts as one caller before its token is known.
