---
title: Check endpoint
type: specification
summary: The request and the responses of the Check service over REST and gRPC, what each status means, the limits on a request, and the health endpoints.
status: evolving
---

# Check endpoint

A service asks the Check service whether a person is a member of a subjectset. [The service's document](../check-service-assume-guarantee.md) says what the answer is worth, and its words are used here.

## Request

```
POST /check
Authorization: Bearer <the caller's token>
Content-Type: application/json

{ "set": "file:design.md#viewer", "subject_token": "<the subject's token>", "revision": "1798675200000000000" }
```

| Field | Holds |
| --- | --- |
| `set` | The subjectset, as `namespace:id#relation`. Its names and its resource id follow the grammar of [Sungma's fact documents](https://github.com/dzong-labs/Sungma/blob/main/docs/specs/fact-documents.md#names). |
| `subject_token` | The token of whoever is asked about. |
| `revision` | The floor, a revision token. Optional. |

- The caller is the identity in the `sub` of the bearer token, and the subject is the one in the `sub` of `subject_token`. Neither can be given as a name.
- Both tokens are JWTs whose `typ` header is `at+jwt` or `application/at+jwt`, in upper or lower case, which [RFC 9068](https://www.rfc-editor.org/rfc/rfc9068) gives an access token. An ID token isn't one.
- A field that isn't in the table is refused, and so is one given twice.
- `traceparent` may carry a trace id, as [Trace Context](https://www.w3.org/TR/trace-context/) gives it. The service starts a new trace when it is missing or malformed. A trace id is for correlation only, since a caller can send any.

## Response

```json
{ "request_id": "sungma-1", "verdict": "member", "revision": "1798675200000000000" }
```

| Field | Holds |
| --- | --- |
| `request_id` | The id the service gave the request. Its logs have the same one, and so does its event, when it has one of its own. A request that is only counted, as one that gets a 429 is, has none. |
| `verdict` | `member` or `not_member`. |
| `revision` | The revision token of the `R` the question was evaluated at. |

A revision token is a string, because its number is too big for a JavaScript number. A caller sends it back unchanged.

Only a 200 holds a verdict. Every other response holds `request_id` and `error`, a short text that says what its status means. For a 400 it also says what is wrong with the request.

## Statuses

| REST | gRPC | Means | Try again |
| --- | --- | --- | --- |
| 200 | `OK` | A verdict. | |
| 400 | `INVALID_ARGUMENT` | The request is malformed, a name breaks the grammar or its limit, or the subject token isn't valid. | No |
| 401 | `UNAUTHENTICATED` | There is no valid bearer token. | With a valid token |
| 403 | `PERMISSION_DENIED` | The caller isn't a checker of the relation, or no relation of the name is live. | No |
| 413 | `INVALID_ARGUMENT` | The whole request is too large. | No |
| 429 | `RESOURCE_EXHAUSTED` | The caller is over its rate limit. | After the wait in `Retry-After` |
| 500 | `INTERNAL` | An error on the service's side that another try won't clear, such as bad data in the store or the depth limit. | No |
| 503 | `UNAVAILABLE` | An error that another try may clear: a failed read, a floor ahead of the latest, a token that can't be checked because the issuer's keys can't be had, or an event that couldn't be recorded. | Yes |

- The bearer token is looked at first, then the caller's rate limit, then the rest of the request, then whether the caller is a checker, and last whether its `revision` is ahead of the latest. The first that fails gives the status.
- A 403 doesn't say which of its two causes it was.
- A 500 or a 503 isn't a verdict, and doesn't say whether it came from the caller's check or the question's.
- A token whose `sub` or client id is past its limit isn't valid: 401 for the bearer token, and 400 for the subject's.
- Over gRPC the fields of the request and of a verdict are the same. On every status but `OK`, `error` is the status message, and the request id is in the response metadata, under `request-id`. The bearer token is in the `authorization` metadata, and the wait of a `RESOURCE_EXHAUSTED` is in `retry-after`.

## Limits

Those on names, resource ids and identities are [the limits of Sungma's fact documents](https://github.com/dzong-labs/Sungma/blob/main/docs/specs/fact-documents.md#limits).

| What | At most |
| --- | --- |
| A namespace name | 256 bytes |
| A relation name | 64 bytes |
| A resource id | 512 bytes |
| An identity, in the `sub` of either token | 255 bytes |
| A client id, in either token | 255 bytes |
| The whole request, its tokens included | 16 KB, which is 16,384 bytes |

## Health

`GET /health/liveness` and `GET /health/readiness` are for whatever runs the service. They take no token, so the deployment's network has to keep them from everyone else. No request to them has an event.

- **Liveness** answers 200 when the process is running. It makes only fast checks, inside the process, so it never fails because of a dependency.
- **Readiness** makes the slow checks, and lists each dependency with its state.

```json
{
  "status": "Degraded",
  "version": "0.1.0",
  "dependencies": { "store": "Healthy", "identity_provider": "Unhealthy", "event_store": "Healthy" }
}
```

Both hold the service's version.

| Status | Code | When |
| --- | --- | --- |
| `Healthy` | 200 | Every dependency can be reached. |
| `Degraded` | 200 | One can't, and the node still gives reliable verdicts: the identity provider can't be reached, and the signing keys the node holds are younger than the maximum age. |
| `Unhealthy` | 503 | The node can give no verdict: it can't reach the store, it can't record events, or the signing keys it holds are older than the maximum age, or it has none. |

## Logs

The logs are for whoever runs the service. They hold:

- at the start, the service's version and its settings, without secrets
- each failure on the service's side, with the request's id, its trace id and what failed

[G24](../check-service-assume-guarantee.md#guarantees) says what they never hold.

## Settings

These are in the service's TOML file:

- the issuer the service trusts, and the audience its tokens must name
- the address of the issuer's signing keys, optional. Without it, the service takes the address from the issuer's discovery document. The keys are fetched over https only, unless the address is on the same machine.
- the signing algorithms a token may use, all of them asymmetric: ES256 unless it is set
- how far the issuer's clock and the service's may differ when a token's times are checked, 5 minutes unless it is set. That is also the most, and the service doesn't start with more.
- the maximum age of the issuer's signing keys, 1 hour unless it is set
- the least time between a fetch of the keys and the next that a token asks for, 30 seconds unless it is set
- the least time between a failed fetch and the next, 10 seconds unless it is set
- how long to wait for each request to the issuer, 10 seconds unless it is set
- the rate limit for every caller ([G23](../check-service-assume-guarantee.md#guarantees)), and any that replace it for single client ids
- how long to wait for an event to be recorded, 1 second unless it is set
- the interval at which an event gives the counts of refused requests, and how many addresses are counted by name ([G19](../check-service-assume-guarantee.md#guarantees))
- the limit on the facts followed in a row ([G17](../check-assume-guarantee.md#guarantees))
