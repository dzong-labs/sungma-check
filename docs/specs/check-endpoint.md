---
title: Check endpoint
type: specification
summary: The request and the responses of the Check service over REST and gRPC, what each status and error code means, the limits on a request, and the health endpoints.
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
- The content type is `application/json`, with any parameters.
- The body is one JSON object. A field that isn't in the table is refused, and so is one given twice.
- A revision token is a string of decimal digits, and its number is a u64.
- The scheme of `Authorization` is read in any case, and a request with more than one `Authorization` header has no valid bearer token.
- `traceparent` may carry a trace id, as [Trace Context](https://www.w3.org/TR/trace-context/) gives it. The service starts a new trace when it is missing or malformed. A trace id is for correlation only, since a caller can send any.

## Response

```json
{ "request_id": "sungma-1", "verdict": "member", "revision": "1798675200000000000" }
```

| Field | Holds |
| --- | --- |
| `request_id` | The id the service gave the request. Its logs have the same one, and so does its event, when it has one of its own. A request that is only counted has no event of its own, and one that gets a 429 has no request id. |
| `verdict` | `member` or `not_member`. |
| `revision` | The revision token of the `R` the question was evaluated at. |

A revision token is a string, because its number is too big for a JavaScript number. A caller sends it back unchanged.

```json
{ "request_id": "sungma-1", "code": "floor_ahead", "error": "the revision is ahead of the latest; try again" }
```

Only a 200 holds a verdict. Every other response to `POST /check` holds `code`, one of [the codes](#codes), `error`, a short sentence that says what the code means, and, except a 429, `request_id`. For a 400 it also says what is wrong with the request, and never repeats what was sent. Every response has `Cache-Control: no-store`, and a 401 has `WWW-Authenticate: Bearer`. The wait of a 429 is in whole seconds, rounded up, and at least 1. Another path gets a 404, and another method a 405.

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

- The bearer token is looked at first, then the caller's rate limit, then the rest of the request, then whether the caller is a checker, and last whether its `revision` is ahead of the latest. The first that fails gives the status and the code.
- A 403 doesn't say which of its two causes it was.
- A 500 or a 503 isn't a verdict. `floor_ahead` comes only from the question's check. `failed` and `unavailable` don't say whether they came from the filter's check or the question's.
- A token whose `sub` or client id is past its limit isn't valid: 401 for the bearer token, and 400 for the subject's.
- Over gRPC the fields of the request and of a verdict are the same. On every status but `OK`, `error` is the status message, and the response metadata holds the code, under `error-code`, and the request id, under `request-id`. The bearer token is in the `authorization` metadata, and the wait of a `RESOURCE_EXHAUSTED` is in `retry-after`.

## Codes

A program tells errors apart by `code`, not by the sentence in `error`.

| Code | REST | Means |
| --- | --- | --- |
| `malformed_request` | 400 | The request is malformed, or a name breaks the grammar or its limit. |
| `invalid_subject_token` | 400 | The subject token isn't valid. |
| `invalid_bearer_token` | 401 | There is no valid bearer token. |
| `not_a_checker` | 403 | The caller isn't a checker of the relation, or no relation of the name is live. |
| `request_too_large` | 413 | The whole request is too large. |
| `rate_limited` | 429 | The caller is over its rate limit. |
| `failed` | 500 | An error on the service's side that another try won't clear. |
| `floor_ahead` | 503 | The floor is ahead of the latest. |
| `unavailable` | 503 | Any other error that another try may clear. |

- A code's meaning never changes, and a code is never used again for something else. The sentence in `error` may change.
- The codes are the same over REST and gRPC.
- When the event store fails to record the event, or takes too long, the answer is `unavailable`, whatever it would have been. Only a refusal keeps its code.

## Events

[Events](events.md) has each event the service records, and its fields.

- A request turned away with a 400 or a 413, or with a 503 for its subject token, has an event of its own when its caller is known and within its rate limit.
- A request without a valid bearer token, or with one that can't be checked, has an event of its own when there is room to record it, and is counted when there isn't, or when recording it fails. A node records 16 of these at once, apart from the other events. The reply is the same either way.
- A request over the rate limit is only counted.
- The counts are recorded at each `refused.count_interval`, and once more when the process stops cleanly.

## Network address

The event of a request without a valid bearer token, and the counts, hold the network address that the deployment's own edge saw.

- With `address_header` set, it is the last value of that header: of the last such header, what follows its last comma. An edge appends what it saw there, so what a request states comes before it.
- Without it, it is the address of the connection's peer.
- It is an IP address, or one with a port, which is left out. Anything else is no address. The service never takes the peer's in place of the header's, and never records the text it could not read.

The edge has to set or append the header on every request, since a value that only the request gave would be taken for the edge's.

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

The whole request is the request line, the headers and the body together, each header counted as its name, `: `, its value and a line break.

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

- Each dependency is `Healthy` or `Unhealthy`. A reply holds nothing but states and the version, never what failed.
- The store is reached when its head can be read. The event store is reached when it says so without recording an event. The one that writes lines is reached unless its output is stuck, or its last write failed and it still can't be written to. An output that is closed shows only once an event can't be written to it. Both are asked at the same time, each for no longer than `health_wait`, after which it counts as not reached.
- The event store that readiness asks is that of the answers' events alone. A failure to record a request without a valid token keeps no verdict back, so its store isn't asked.
- Readiness doesn't ask the issuer. The identity provider can't be reached when the last fetch of the signing keys failed, or when the keys the node holds are older than the maximum age or it has none.
- Every response of both has `Cache-Control: no-store`. Neither is rate limited.
- They can be served on the port of `POST /check` or on another.

## Signing keys

The service gets the issuer's keys when it starts, and then looks every `jwks_retry` whether to get them again. It does when they are past three quarters of `jwks_max_age`, when the last fetch failed, or when it has none, and never sooner than `jwks_retry` after a failed fetch. A failure doesn't stop it looking. A token can also have them fetched ([G15](../check-service-assume-guarantee.md#guarantees)).

## Logs

The logs are for whoever runs the service. They go to standard error, and events that are written as lines go to standard output, so the two don't mix. Each entry has a level, a `message` and named fields.

| Entry | Level | Fields |
| --- | --- | --- |
| A request failed on the service's side | `ERROR` | `request_id`, `trace_id`, `failed`, and `error` unless it is a panic |
| The counts of refused requests were not recorded | `ERROR` | `trace_id`, `error` |
| A fetch of the signing keys failed | `WARN` | `error` |
| A fetch of the signing keys works again, after one that failed | `INFO` | |
| Readiness didn't reach a dependency | `WARN` | `dependency`, as readiness names it, and `error` |
| The service started | `INFO` | `version`, and each setting by its name |

| `failed` | What failed |
| --- | --- |
| `filter_check` | The check of whether the caller is a checker gave an error. |
| `question_check` | The check of the caller's question gave an error. |
| `event` | The event wasn't recorded. |
| `subject_token` | The subject token couldn't be checked, because the issuer's keys can't be had. |
| `panic` | A task that serves the request panicked. |

- A failure to record the event of a request without a valid bearer token, or with one that couldn't be checked, has at most one entry in each `refused.count_interval`.
- There is one entry for each failure, so a request that fails in two ways has two. Its `trace_id` is the one its `traceparent` carries, or a new one, as for any request.
- A check's error whose only reason is a floor ahead of the latest is not a failure of the service. Neither is a refusal, a malformed request, a token that isn't valid or a 429. None of them is logged, and one whose event isn't recorded is logged only as that failure.
- A fetch of the keys has one entry, however many tokens waited for it. A bearer token that couldn't be checked for want of the keys has no other entry, so that a caller without a valid token can't fill the logs.
- Readiness logs nothing of a dependency it reaches. Its entries have no request id or trace id.
- The settings are given without secrets. `issuer` and `audience` are given exactly as written, since a token's claims are compared with them exactly. `jwks_url` is given without user info, query or fragment, and of `rate_limit.clients` only how many there are.
- A panic's text is never written, by the service or by the panic hook of its process, since it could hold anything.

[G18 and G24](../check-service-assume-guarantee.md#guarantees) say what the logs never hold.

## Settings

These are in the service's TOML file. A name the service doesn't know is refused, and the service doesn't start while a setting breaks its rule. A duration is a string in the form `[d.]hh:mm:ss[.fffffff]`.

```toml
issuer = "https://idp.example.com"
audience = "sungma-check"
jwks_max_age = "00:30:00"

[rate_limit]
requests_per_second = 100

[rate_limit.clients]
billing = 500
```

| Name | Holds | Unless it is set | Rule |
| --- | --- | --- | --- |
| `issuer` | The issuer the service trusts. | Required | https, unless it is on the same machine, with no user info, query or fragment |
| `audience` | The audience its tokens must name. | Required | Not empty |
| `jwks_url` | The address of the issuer's signing keys. | The address in the issuer's discovery document | https, unless it is on the same machine |
| `algorithms` | The signing algorithms a token may use. | `["ES256"]` | At least one of `RS256`, `RS384`, `RS512`, `PS256`, `PS384`, `PS512`, `ES256`, `ES384` and `EdDSA`, all of them asymmetric |
| `clock_skew` | How far the issuer's clock and the service's may differ when a token's times are checked. | `00:05:00` | At most 5 minutes |
| `jwks_max_age` | The maximum age of the issuer's signing keys. | `01:00:00` | Above zero |
| `jwks_refetch` | The least time between a fetch of the keys and the next that a token asks for. | `00:00:30` | Above zero, and shorter than `jwks_max_age` |
| `jwks_retry` | The least time between a failed fetch and the next. | `00:00:10` | At least 1 second, and shorter than an eighth of `jwks_max_age`, so that a renewal that fails is tried again before the keys are too old |
| `jwks_timeout` | How long to wait for each request to the issuer. | `00:00:10` | Above zero |
| `event_wait` | How long to wait for an event to be recorded. | `00:00:01` | Above zero |
| `health_wait` | How long readiness waits for the store, and for the event store. | `00:00:01` | Above zero |
| `refused.count_interval` | How often the counts of refused requests are recorded ([G19](../check-service-assume-guarantee.md#guarantees)). | `00:01:00` | Above zero |
| `refused.addresses` | How many network addresses are counted by name in one interval. | `1000` | Above zero |
| `address_header` | The header in which the deployment's edge gives the [network address](#network-address). | None: the connection's peer | A header name |
| `rate_limit.requests_per_second` | The rate limit of every caller ([G23](../check-service-assume-guarantee.md#guarantees)). A caller may send that many at once, and then one more each time that share of a second has passed. | Required | Above zero |
| `rate_limit.clients` | Rates that replace it for single client ids. | None | Each above zero, and each client id from 1 to 255 bytes |

The file also holds the limit on the facts followed in a row ([G17](../check-assume-guarantee.md#guarantees)).
