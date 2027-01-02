---
title: Check service assume-guarantee
type: note
summary: The guarantees the Check service owes its callers, the assumptions each rests on, and the edge cases that test each statement.
status: evolving
---

# Check service assume-guarantee

The Check service takes a question over REST or gRPC, authorizes the caller, and answers with what the [Check library](check-assume-guarantee.md) gives. The library evaluates the question. The service finds out who the caller and the subject are, refuses a request it can't answer, and records an event before it answers.

The service rests on [the library's guarantees](check-assume-guarantee.md#guarantees), and the answer it gives is taken from the library's result, so what they say of a verdict or an error holds for a caller that the filter lets through ([G12](#guarantees)), with one exception. When the event isn't recorded, the caller gets an error that says to retry ([G10](#guarantees)), whatever the library returned. So [G9](check-assume-guarantee.md#guarantees) then owes the caller no verdict, and a failure to record joins the causes for which [G14](check-assume-guarantee.md#guarantees) says to retry. The library's guarantees aren't repeated here. The two documents share one run of G, A and E numbers, and each number is in one of them. Words follow [Sungma's glossary](https://github.com/dzong-labs/Sungma/tree/main/docs/glossary).

This says what the service must do. [Check endpoint](specs/check-endpoint.md) has the form of a request and of each response, the limits, the logs and the settings.

## Model

The symbols and the words of [the library's model](check-assume-guarantee.md#model) carry over, *caller* excepted.

- A *caller* is whoever sends the request to the Check service, which is a service. A person asks through one, and is then the subject and not the caller.
- A *request* is a question sent to the service, with a token for the caller and one for the subject. These tokens name identities. It is *well formed* when it has the form, is no larger than the limit on a whole request, and its question keeps to the grammar and the size limits. A *revision token* names a revision, and is another thing.
- A *checker* of a relation is a member of that relation's `checker` subjectset. For the relation `r` of namespace `N`, that is `sungma.check:N/r#checker`. By [Sungma's authorization spec](https://github.com/dzong-labs/Sungma/blob/main/docs/specs/sungma-authorization.md), a caller is one when no `excluded` fact names it for the relation, and either a `checker` fact does or it is a checker of the whole of `N`. It is a checker of the whole of `N` when a `checker` fact names it for `N` and no `excluded` fact does. A fact names a caller itself or through a group.
- The *filter* stands in front of the service's handlers. It authorizes the caller, by a call to the library that asks whether the caller is a checker of the relation in the question. That call is one check, and the caller's question is another. G12 says how the two go together.
- An *answer* is a verdict, with the revision token of the `R` of the question's check, or an *error*, which says only whether to retry and, when a floor ahead of the latest is all that kept the question's check from a verdict, that it is. The verdict is that of the question's check. An error can come from that check, from the filter when it can't tell whether the caller is a checker, from a token that the service can't tell to be valid or not (G15), or from an event that couldn't be recorded.
- A *refusal* is what the caller gets when the service turns the request away for what it is or who sent it: no valid token for the caller or the subject, a request that isn't well formed, a caller over its rate limit, or one that isn't a checker. It isn't an answer.
- An *event* is the record of a request, or of a count of them. G19 says what is recorded of a request that isn't well formed, has no valid token for the caller or for the subject, or is over the caller's rate limit. For any other request, it holds the request: its id, when it was received, the caller's identity and client id, and the question. It holds the result of the filter's check and that of the question's, each a decision or an error, with its grounds and reasons as [the library](check-assume-guarantee.md#model) returned them. Where the filter had no relation to ask about, because none of the name is live or that couldn't be read, the event says so in place of its result. The result of the filter's check also names the relation whose checkers it asked about, by its epoch, so that the check can be played back ([G4](check-assume-guarantee.md#guarantees)) even when another relation of the name is live at its revision. Each result, and what stands in its place, names its revision, or none when the latest couldn't be read. When the filter doesn't let the caller through, there is no result for the question. The caller and the question are held as text. Around that, every event has an *envelope*: an id, the event's type and the version of its schema, the service that made it with that service's version, node, process and run, the run's next number, when it was recorded, and a trace id. A *run* is one sequence of numbers that a process gives its events, starting at 1. A process may keep more than one, and each has an id of its own. Events go to the event store. Watch owns them and decides who reads them.
- A *log* is for whoever runs the service, and isn't an event. It may be lost, and nothing here rests on one.

## Guarantees

These are the same for every implementation.

G12. **Authorizes the caller.** The service evaluates a question only for a caller it has authorized: for a question about `N:o#r`, one that is in the closure of `sungma.check:N/r#checker`. Whether it is, is a question of its own, which the filter puts to the library. The library authorizes nobody, so that question is evaluated without authorizing the caller again. A caller is made a checker of one relation or of one namespace at a time, never of everything.
- The filter comes first. It asks the library which relation of the name is live, and then whether the caller is one of its checkers. Only when the answer is member is the caller's question evaluated. Each of the three is at the latest, asked for after the one before ([G4](check-assume-guarantee.md#guarantees)). So the caller's question is evaluated at a revision no earlier than the one at which the caller was found to be a checker.
- The floor is the caller's question's alone. One that is ahead of the latest is an error for a checker, and anyone else is refused.
- A caller whose membership in `checker` was ended by a write acknowledged before the request was received is refused, whatever floor it sends. It doesn't matter whether a `checker` fact was retired, an `excluded` one written, or the relation or its namespace retired.
- A caller whose membership ends while its request is being answered may get that one answer, and the answer may take in writes made after the membership ended. So may a checker of a relation that is retired and introduced again under the same name during the request, about the new relation. This is an accepted limit.
- A fact that names a caller for one relation, `checker` or `excluded`, is about that relation, not its name. It doesn't pass from a retired relation to a later one of the same name, so `N/r` stands for the relation of that name that the filter finds live, told apart by its epoch. When none is live, it has no checkers. A checker of the whole of `N` may ask about every relation live in `N` that no `excluded` fact names it for, a later one of the same name included. A namespace created again after it was retired has none of the old one's checkers, and none of its excluded callers.
- Only member lets the caller through. Not member refuses it, and so does a name with no live relation. The refusal is the same for both, whether or not Sungma has a record of the names. A caller made a checker after the filter's check read the latest is refused.
- When the filter can't tell, the caller gets an error and not a refusal, and the question isn't evaluated. That is so when the filter's check gives an error, or when the latest, or whether a relation of the name is live, couldn't be read. The error says whether to retry, by the causes of [G14](check-assume-guarantee.md#guarantees).
- A request that isn't well formed is refused before that, and the caller may be told why. A name with no live relation isn't a fault of that kind.

Rests on [G4](check-assume-guarantee.md#guarantees) for which relation of the name is live, on [A1](check-assume-guarantee.md#assumptions), on [A5](check-assume-guarantee.md#assumptions) for how soon a former checker is refused and for the order of the two revisions, on A6 for who the caller is, and on A10 for a `checker` fact on a namespace reaching its relations and nothing else.

G10. **Recorded.** Each well-formed request with a valid token for the caller and for the subject, and within the caller's rate limit, has one event. G19 says what is recorded of the others. Before a verdict is returned, the request's event, which agrees with it, has been recorded. An error has an event too, unless recording is what failed. When the event of a request that isn't refused can't be recorded, the caller gets an error that says to retry, whatever the library returned, and whether or not its question was evaluated. An event can exist for an answer the caller never received, because the service stopped, or gave up on recording, in between. A run's numbers have no gaps except where an event wasn't recorded, or is still being recorded, so a missing event shows, unless every later event of that run is missing too. Rests on A4.

G11. **Tells the caller no more than the answer.** The answer carries no grounds, and no reason but one: that the caller's own floor is ahead of the latest. A verdict on a question with a name, resource id or identity Sungma has no record of is not member, the same as for any subject that is out, so not member never tells the caller which of them exist. Another answer can: member shows that the relation exists, and an error that says not to retry shows that something is stored under the name. Any error from the evaluation, one that says to retry included, shows that every name, resource id and identity in the question has a record, since a question with one that has none is answered from the lookup alone ([G9](check-assume-guarantee.md#guarantees)). Rests on no assumption.

G15. **Knows the caller.** The caller is the identity that its token names, never one that the request states. A request without a valid caller token is refused before anything else in it is looked at. A token is checked against keys of the issuer that the service got no longer ago than a set age. When its keys are older, or the token names a key it doesn't hold and it couldn't get the issuer's keys again, the service can't tell whether the token is valid, and the caller gets an error that says to retry, not a refusal. Tokens signed with a key it holds are still accepted until that age. When it got the issuer's keys less than a set time before, it doesn't ask again, and a token that names a key not among them is refused. So an issuer has to publish a key before it signs with it. A service that sends somebody else's token as its own asks as that person, and is refused unless that person is a checker (G12). The event names this identity as the caller, and not the Check service. Rests on A6.

G16. **Knows the subject.** The subject is the identity that a second token names, the subject's own, and never one that the request states. So a caller can ask only about somebody whose token it holds. One that asks about itself sends its own token as both, which is the only case of one token for two parts. A subject's token is checked as a caller's is (G15), and a question without a valid one is refused. The library takes a subject of any kind, but a subjectset or a resource member has no token, so only Sungma's own services can ask about one. Rests on A6.

G18. **Keeps tokens to itself.** No key, and no token that a request presents as one, appears in an answer, a refusal, an event or a log. An event names the caller and the subject by identity. Rests on no assumption.

G24. **Logs name nobody.** No log holds an identity, a question, or anything else about a person, or says who asked about whom. That is in the events, which only those Watch lets may read. Rests on no assumption.

G19. **Records refusals.** Refusals are recorded too, as answers are (G10):
- **From a known caller within its rate limit,** each has an event that says who the caller was, what it asked and why it was refused, which is what the filter's result says. It is the request's one event, and takes the next number of the run that the answers' events are in. When the request wasn't well formed, or the subject token wasn't valid or couldn't be checked, the event says only that, and holds nothing of what was sent.
- **Without a valid caller token,** each has an event too, within the limits below, since an attempt to get in is what someone watching for attacks needs to see. It holds the request's id, and says when, from what network address, and what was wrong with the token: none, malformed, badly signed, expired, not valid yet, meant for another service, without a `sub` or a client id, or with one past its size limit (A6). The address is the one that the deployment's own edge saw, never one that the request states. When the issuer did sign the token, the event names the identity in it, if there is one within the limit. It holds nothing else of what was sent.
- **With a caller token that the service can't tell to be valid or not** (G15), a request gets an error, and is recorded as one without a valid token is. The event says that the token couldn't be checked, and names nobody.
- **Over the rate limit** (G23), a request has no event of its own. It is counted for its client id, and the refusal goes back at once.
- **Those of the last three kinds are kept apart** from the rest, with room and a run of their own for their events, so a flood of them can't keep a verdict from being recorded. When those without a valid token, or with one that couldn't be checked, come faster than they can be recorded, or more of them than a set number come in one interval, the ones left out are counted by cause and address, for a limited number of addresses, and the rest by cause alone. The counts name no identity, even one in a token that the issuer signed. An event gives the counts, those for each client id too, at a set interval, so a flood shows as one. Counts that couldn't be recorded are kept for the next such event. A process that stops loses at most the counts of one interval, and those it couldn't record before.
- If a refusal can't be recorded, the request is refused all the same.

A request that the HTTP server can't read, or whose head is past its limit, has no event and isn't counted. Whatever stands in front of the service can log it. Rests on A4.

G20. **Keeps names from other callers.** Member shows that a relation exists, and an error from the question's check can show that something is stored under the name (G11). Only a checker of the relation gets that far, and the refusal the others get is the same when no relation of the name is live (G12). An error from the filter can tell a caller more: that a relation of the name is live, when the filter got as far as asking who its checkers are, or that something is stored under the name, when that is what couldn't be read. It comes only of a failed read, bad data, a contradictory subject or a limit, and never says which. Rests on no assumption.

G21. **Bounded requests.** A request past [a size limit](specs/check-endpoint.md#limits), on the whole of it or on a part, is refused before it is evaluated. The service reads no more of it than the limit on the whole. What one evaluation may cost is [G17](check-assume-guarantee.md#guarantees). Rests on no assumption.

G23. **Limits each caller's rate.** A node refuses the requests of a caller past its limit, and says how long to wait. It looks at this right after the caller's token, before it reads the rest of the request or checks the subject's token. It counts by the client id in the caller's token, and the deployment sets the limits. Each node counts on its own, so with `k` nodes a caller can get up to `k` times its limit. Rests on A6.

G22. **Ends.** Every request ends in an answer or a refusal. A check ends ([G7](check-assume-guarantee.md#guarantees)). The service waits for an event to be acknowledged only as long as a setting says, and then counts it as not recorded (G10, G19), so an event store that never answers holds up no request for longer. Rests on [A1 and A3](check-assume-guarantee.md#assumptions).

## Assumptions

The service rests on [the library's assumptions](check-assume-guarantee.md#assumptions) too, and they are stated there: A1, A3, A5, A7 and A8. *Trusted* means the same here: the service cannot see it fail.

A4 is about the store the service records events in, which has to be shown to meet it.

A4. **Durable events.** Once the event store acknowledges an event, the event is never lost or changed, and the store holds only events that the service's own processes sent. Trusted, but a lost event shows as a gap, as far as G10 says. A file on the node doesn't meet this by itself: an acknowledged event is synced to disk, but whoever can write the file can change it, and the disk can be lost. A deployment that relies on it has to guard against both.

A6, A9 and A10 are about what stands around the service. A deployment has to be shown to meet them.

A6. **A valid token names who it was issued to.** A token is valid when it is an access token, was signed by the one issuer the service trusts, was meant for the service, hasn't expired, isn't for a later time, and has both a `sub`, which is the identity it names, and a client id, which names the client it was issued to, each within [its size limit](specs/check-endpoint.md#limits). Each of these times is read with [a set allowance](specs/check-endpoint.md#settings) for the issuer's clock and the service's differing. The issuer gives a token only to the identity it names, or to someone acting for it, and the token shows which, and each identity belongs to one person or service for good, and each client id to one client. Trusted. A stolen token is valid until it expires, and the service can't tell.

A9. **Private connections to the service.** What passes between a caller and the service, and between the service and the event store, can't be read or changed on the way, and each side knows it has reached the right one. Trusted.

A10. **Every relation of a customer's namespace is linked to it.** From the write that introduces such a relation, the view holds one `parent` fact from its `sungma.check` resource, to its namespace's. A namespace's own resource there has none. Sungma's own relations have no such link, and no `checker` fact, so nobody is a checker of them. The view gives `sungma.check` the rewrites that Sungma's authorization spec gives it. Write stores all of this, and no caller can change it. Trusted. Without its link, a relation would have only the checkers that facts name for it, and a checker of the whole namespace would be refused on it. With a link to another namespace, it would have that one's checkers too.

| Guarantee | Rests on |
| --- | --- |
| G12 | A1, A5, A6, A10 |
| G10 | A4 |
| G11 | none |
| G15 | A6 |
| G16 | A6 |
| G18 | none |
| G24 | none |
| G19 | A4 |
| G20 | none |
| G21 | none |
| G23 | A6 |
| G22 | A1, A3 |

## Security

What somebody might try against the service, and which statement stops it. When in doubt, the service refuses or gives an error, and never answers member. What somebody might try against the evaluation or the stores is in [the library's document](check-assume-guarantee.md#security).

| Attempt | Stopped by |
| --- | --- |
| Call the service without being known to it | G15 |
| Claim to be another service | G15, A6 |
| Use a token held for somebody else as one's own | G12, unless that person is a checker, as said below |
| Ask about a relation without being one of its checkers | G12 |
| Keep asking about a relation after one is no longer a checker of it | G12: membership is evaluated for every request, at the latest revision, except as said below |
| Ask about somebody who never came to the caller | G16 |
| Reach a set whose relation one isn't a checker of, by pointing a fact of one's own at it | G16: only for somebody whose token one holds |
| Learn which names exist | G20, as far as it goes, and the one refusal of G12 |
| Learn from not member which names exist, or why somebody isn't a member | G11 |
| Wear the service out with an oversized request, or with many | G21, G23 |
| Get a verdict without leaving a trace | G10 |
| Change events, or add false ones | A4 |
| Act without leaving a trace, or try one relation after another | G19: refusals are recorded too, or counted |
| Fill the event store without a token, or past one's rate limit, so that no verdict can be recorded | G19: those are kept apart, and counted |
| Try to get in without a valid token, unseen | G19: each attempt has an event, or is counted in one |
| Collect tokens from logs or events | G18, for those that were sent as tokens |
| Learn from the logs who asked about whom | G24 |
| Listen in, or change an answer on the way | A9 |

What the service doesn't stop, besides [what the library doesn't](check-assume-guarantee.md#security):

- **A stolen token,** until it expires (A6).
- **One answer to a caller that stops being a checker during its request.** G12 accepts this limit.
- **A key the issuer withdraws.** A token signed with it is accepted until the service next gets the issuer's keys, at the latest when those it holds reach the set age (G15).
- **A caller excluded from a namespace and named for one of its relations.** It still gets answers about that relation (G12). No single fact takes a caller out of everything: to stop one, the `checker` facts that name it are retired, and it is taken out of the groups that are checkers.
- **The wrong caller made a checker.** The service goes by the facts, and Write decides who may write them.
- **A checker's token in other hands.** A caller holds the token of everyone it asks about. When one of them is a checker, a person or another service, it can send that token as its own and ask as them (G15), and the event names them.
- **Learning that a relation is live from an error.** G20 says what an error from the filter shows, and E54 is a case of it.
- **Many requests without a valid token.** They have no caller to count against (G23). Limiting them by address is for the deployment's edge.
- **A token put where a name or an id belongs.** When it fits the grammar, it is recorded as part of the question.

## Proofs and tests

[The library's proofs](check-assume-guarantee.md#proofs-and-tests) say what its verdicts mean. The service's are of the filter in front of it (G12), and of what one process does, step by step, while its requests interleave and may stop after any step (G10, G19).

## Edge cases

The relations are those of [the library's edge cases](check-assume-guarantee.md#edge-cases).

### The relation asked about

E42. **A checker of one relation.** The billing service is in `sungma.check:invoice/viewer#checker` and in no other. It gets answers about `invoice:7#viewer`, and is refused on `invoice:7#payer` and `file:x#viewer`. Tests G12.

E31. **No longer a checker.** Mallory's service is in `sungma.check:file/viewer#checker` until 101, when that fact is retired. At 102 bob is added. A request received once the write at 101 is acknowledged is refused, even with a floor of 100. For a request under way, the filter's check can be at 100 and the question's at 102. Mallory's service then gets that one answer, and it takes in bob. When the filter's check is at 101 or later, it is refused. Tests G12.

E48. **Nobody is a checker of a relation that isn't live.** Of the two questions in [E9](check-assume-guarantee.md#nothing-there), one names a retired relation and the other a name Sungma has no record of. The service evaluates neither: the relation has no checkers, so both get the same refusal, and each event says that no relation of the name is live, and at which revision. Tests G12, G19, G20.

E57. **Replaced during the request.** The billing service is a checker of `file/viewer`, and not of all of `file`. While its request is being answered, the relation is retired, and another of the same name is introduced. When the filter found the first one live, the billing service may get that one answer, about the second, or not member when the second isn't introduced yet. Its next request is refused. Tests G12.

E58. **A floor ahead, from two callers.** The latest is 10, and each request has a floor of 11. The billing service, a checker of `file/viewer`, gets an error that says its floor is ahead, and to retry. The event holds that it is a checker, at 10, and the question's error. Mallory's service isn't a checker, and is refused. If the latest has reached 11 by the time the question's check reads it, the billing service gets a verdict. Tests G12, G20.

E47. **A refused request.** The billing service asks about one relation after another and is refused on each. Each refusal has an event that names the service and what it asked about. Tests G19.

E49. **An excluded caller.** The billing service is a checker of all of `invoice`, through a group it's in. An `excluded` fact names it for `invoice/payer`. It gets answers about `invoice:7#viewer`, and is refused on `invoice:7#payer`, even when a `checker` fact names it for `invoice/payer` too. With the `excluded` fact on `invoice` instead, it is refused on both. When a `checker` fact then names it for `invoice/viewer`, it gets answers about `invoice:7#viewer` again, and is still refused on `invoice:7#payer`. Tests G12.

E54. **The filter can't tell.** The facts about who the checkers of `file/viewer` are can't be read. Mallory's service, which isn't one, asks about `file:x#viewer` and gets an error that says to retry. The event holds the filter's error and no result for the question. When what was read is bad data, the error says not to retry. About a name with no live relation it is refused as ever, so the error shows it that `file/viewer` is live. Tests G12, G19, G20.

### Recording

E27. **The event store is down.** The library reaches a verdict on the caller's question and the service can't record it. The caller gets an error that says to retry. A caller that isn't a checker is refused, as it would have been. Tests G10, G19.

E28. **Recorded, not returned.** The service stops after the event is recorded and before the caller has the answer, or the acknowledgement comes after the service has stopped waiting for it (G22). The event stays, for a verdict nobody received. A retry makes a second event with its own id. Tests G10, G22.

E52. **Two that look alike.** A checker of `file/viewer` asks about `file:x#viewer`, once for somebody Sungma has no record of and once for somebody it has, who isn't a member. Both answers are not member, with nothing to tell them apart but the revision token. Tests G11.

E53. **One event, two checks.** The billing service asks whether bob is in `invoice:7#viewer`. The one event holds that billing is a checker of `invoice/viewer`, with the facts that show it, and the verdict on bob. When billing isn't one, it holds the filter's not member, and no result for bob. When the filter can't read the latest, the event holds the filter's error, and no result for bob. Tests G10, G12, G19.

### Tokens

E41. **No caller token.** The request is refused, and nothing is evaluated. The same for one that has expired, one whose time hasn't come, an ID token, one with no `sub` or no client id, one meant for another service, and one signed by another issuer. A header that names a caller changes nothing. Each has an event with its address and what was wrong. The expired one names the identity in it, since the issuer signed it, and the one signed by another issuer doesn't. A million at once are partly counted, and verdicts go on being recorded. Tests G15, G19.

E59. **The issuer can't be reached.** The service holds the issuer's keys, and then can't get them again. The billing service's token is signed with one of them, so it goes on getting answers until the keys reach the set age. A token that names a key the service doesn't hold gets an error that says to retry, since the issuer may have made that key since. Once the keys reach the set age, every token gets that error. When the issuer can be reached, and has no such key, the token is refused. So is one signed with a key that the issuer made just after the service got the others, until the service asks again. Tests G15, G19.

E45. **Somebody else's token as one's own.** The billing service holds bob's token, and sends it both as the caller token and as the subject token. The caller is then bob, who isn't a checker of anything, so it is refused. The event names bob as the caller. Tests G12, G15.

E43. **A name instead of a token.** A caller that is a checker of `file/viewer` asks about `file:x#viewer`, names bob and sends no token of his. It is refused, whether or not bob is a member. Tests G16.

E44. **A way round `checker`.** The billing service isn't a checker of `team/member`. It writes `file:mine#viewer@team:payroll#member`, and asks about `file:mine#viewer`, whose relation it is a checker of. It can ask only about people whose tokens it holds, so it can't go through a list of names. Tests G16.

### Limits

E55. **Over the limit.** A caller's limit is 100 requests a second, and there are two nodes. It sends one of them 150 in a second. That node takes 100, and refuses 50 at once with how long to wait, without reading the rest of them. The 50 have no event of their own. The next event with counts says 50 for that client id. The other node would still take 100. Another caller's requests are answered throughout. Tests G19, G23.

E56. **One name too long.** The set's relation name is 65 bytes. The request is refused before anything is evaluated, and its event names the caller and holds nothing of the set. Tests G19, G21.

## Non-guarantees

[The library's non-guarantees](check-assume-guarantee.md#non-guarantees) hold for the service too.

- Not that whoever sends a token is the one it was issued to (A6).
- What happens to an event after the event store acknowledges it. A consumer, such as an audit tool or a UEBA processor, answers for its own copy, and can check it by the ids and numbers.

## Open questions

- **How other services evaluate.** Write and Read guard their work with questions on Sungma's own relations, and the service answers no caller about those. They need a way to evaluate without it, such as the library or a private route.
- **Guarding a read of the past.** Sungma's authorization spec authorizes a read at the snapshot it reads. The proposal is to authorize at the latest, so someone who has lost access can't read history.
- **Asking about somebody who isn't there.** A job that runs at night has no token of bob's, so it can't ask about him (G16). It may need a separate operation, with checkers of its own.
