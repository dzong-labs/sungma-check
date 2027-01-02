---
title: Events
type: specification
summary: The events the Check service records, with each field of the envelope and of each payload, an example of each, and the rule for changing a schema version.
status: evolving
---

# Events

The Check service records an event for a request, or for a count of requests it refused. [The service's document](../check-service-assume-guarantee.md) says what each holds and when it is recorded (G10, G19), and its words are used here. [Check endpoint](check-endpoint.md) has the requests and their responses.

Each event is one JSON object. The store that writes lines writes each on a line of its own, and the service gives it [two files](check-endpoint.md#event-files). The examples are spread over lines to be read.

No event holds a token or a key.

## Envelope

Every event has these fields. None is ever absent or null.

| Field | Type | Holds |
| --- | --- | --- |
| `id` | string | The event's own id. |
| `type` | string | The kind of event, which says what `data` holds. |
| `schema_version` | number | The version of that kind's schema. |
| `source.service` | string | The service that made the event. |
| `source.version` | string | That service's version. |
| `source.node` | string | The node it ran on. |
| `source.process` | string | The process. |
| `source.run` | string | The run, which is one sequence of numbers of that process. |
| `sequence` | number | The run's number for this event, starting at 1. |
| `time` | string | When the event was made, just before it is recorded, as [RFC 3339](https://www.rfc-editor.org/rfc/rfc3339) has it. |
| `trace_id` | string | 32 hexadecimal digits: the one the request's `traceparent` carried, or a new one. An event of counts has a new one. |
| `data` | object | What the event says, by its `type`. |

A process has two runs. One numbers `sungma.check.request` and `sungma.check.refused_request`. The other numbers `sungma.check.unauthenticated_request` and `sungma.check.refused_counts`.

| `type` | Records |
| --- | --- |
| [`sungma.check.request`](#sungmacheckrequest) | A request that was evaluated, or that the filter didn't let through. |
| [`sungma.check.refused_request`](#sungmacheckrefused_request) | A request of a known caller that was turned away before the filter. |
| [`sungma.check.unauthenticated_request`](#sungmacheckunauthenticated_request) | A request without a valid bearer token, or with one that couldn't be checked. |
| [`sungma.check.refused_counts`](#sungmacheckrefused_counts) | How many refused requests have no event of their own. |

## Schema versions

Each `type` has its own `schema_version`, which starts at 1.

- A new field keeps the version, so a reader ignores a field it doesn't know.
- Any other change raises it: a field removed or renamed, a change of its type or meaning, a new case in which it is absent or null, or a new value for a field whose values are listed here.
- A new kind of event has a new `type`. A `type` is never used again for another kind.

## sungma.check.request

| Field of `data` | Type | Holds | Absent or null |
| --- | --- | --- | --- |
| `request.id` | string | The id of the request, which the response and the logs have too. | Never |
| `request.received_at` | string | When the request was received, as RFC 3339 has it. | Never |
| `request.caller.identity` | string | The caller. | Never |
| `request.caller.client_id` | string | The client its token was issued to. | Never |
| `request.question.set.namespace` | string | The namespace name asked about. | Never |
| `request.question.set.id` | string | The resource id. | Never |
| `request.question.set.relation` | string | The relation name. | Never |
| `request.question.subject` | object | The subject, in one of the [forms of a subject](#subjects), with names as text. | Never |
| `request.question.floor` | string | The revision token the caller sent. | Null when it sent none |
| `filter` | object | The [result](#results) of the filter's check, or what stands in its place. | Never |
| `filter.epoch` | string | The epoch of the relation whose checkers the filter asked about. | Absent when `filter.outcome` is `unasked` |
| `result` | object | The [result](#results) of the question's check. | Null when the filter didn't let the caller through |

### Results

`outcome` says which fields the object has.

| `outcome` | Fields | Means |
| --- | --- | --- |
| `member` | `revision`, `grounds` | The subject is a member. |
| `not_member` | `revision`, `reason` | It isn't. |
| `error` | `revision`, `reasons`, `retry` | There is no verdict. |
| `unasked` | `revision`, `cause` | The filter had no relation to ask about. Only in `filter`. |

| Field | Type | Holds | Null |
| --- | --- | --- | --- |
| `revision` | string | The revision of the check, in decimal. | When the latest couldn't be read, which only `error` and `unasked` allow |
| `grounds` | array | The facts that show the subject is a member. Each has `set`, with `namespace`, `id` and `relation`, and `subject`, in one of the [forms of a subject](#subjects). It holds ids: `namespace`, `relation` and an identity are numbers, and a resource id is a string. | Never |
| `reason` | string | A [reason](#reasons) the subject is not a member without being evaluated. | When it was evaluated |
| `reasons` | array of strings | The [reasons](#reasons) there is no verdict. | Never |
| `retry` | boolean | Whether another try may give a verdict. | Never |
| `cause` | string | `not_live` when no relation of the name is live, or else the [reason](#reasons) that couldn't be read. | When the failed read gave no reason |

### Reasons

`failed_read`, `bad_data`, `floor_ahead`, `limit`, `contradictory` and `not_defined`, as [the library](../check-assume-guarantee.md#model) means them.

### Subjects

A subject is an object with one field.

| Field | Holds |
| --- | --- |
| `identity` | An identity. |
| `subjectset` | `namespace`, `id` and `relation`. |
| `resource_member` | `namespace` and `id`. |

### Example

```json
{
  "id": "id-3",
  "type": "sungma.check.request",
  "schema_version": 1,
  "source": {
    "service": "sungma-check-service",
    "version": "0.1.0",
    "node": "node-1",
    "process": "process-1",
    "run": "id-1"
  },
  "sequence": 1,
  "time": "2027-01-15T08:00:00.25Z",
  "trace_id": "00000000000000000000000000000007",
  "data": {
    "request": {
      "id": "sungma-1",
      "received_at": "2027-01-15T08:00:00.25Z",
      "caller": { "identity": "billing", "client_id": "billing-client" },
      "question": {
        "set": { "namespace": "file", "id": "x", "relation": "viewer" },
        "subject": { "identity": "bob" },
        "floor": null
      }
    },
    "filter": {
      "outcome": "member",
      "revision": "10",
      "grounds": [
        {
          "set": { "namespace": 4246561518, "id": "704517313", "relation": 856779548 },
          "subject": { "identity": 1097859292 }
        }
      ],
      "epoch": "1"
    },
    "result": {
      "outcome": "member",
      "revision": "10",
      "grounds": [
        {
          "set": { "namespace": 2867484483, "id": "4245442695", "relation": 410349263 },
          "subject": { "identity": 2261164244 }
        }
      ]
    }
  }
}
```

## sungma.check.refused_request

A request of a known caller, within its rate limit, that is malformed or too large, or whose subject token isn't valid or can't be checked. It holds nothing of what was sent.

| Field of `data` | Type | Holds | Absent or null |
| --- | --- | --- | --- |
| `request.id` | string | The id of the request. | Never |
| `request.received_at` | string | When the request was received. | Never |
| `request.caller.identity` | string | The caller. | Never |
| `request.caller.client_id` | string | The client its token was issued to. | Never |
| `cause` | string | Why it was turned away, as below. | Never |

| `cause` | Means |
| --- | --- |
| `malformed_request` | The request is malformed, or a name breaks the grammar or its limit. |
| `request_too_large` | The whole request is too large. |
| `invalid_subject_token` | The subject token isn't valid. |
| `unchecked_subject_token` | The subject token couldn't be checked, because the issuer's keys can't be had. |

```json
{
  "id": "id-4",
  "type": "sungma.check.refused_request",
  "schema_version": 1,
  "source": {
    "service": "sungma-check-service",
    "version": "0.1.0",
    "node": "node-1",
    "process": "process-1",
    "run": "id-1"
  },
  "sequence": 2,
  "time": "2027-01-15T08:00:00.25Z",
  "trace_id": "00000000000000000000000000000007",
  "data": {
    "request": {
      "id": "sungma-2",
      "received_at": "2027-01-15T08:00:00.25Z",
      "caller": { "identity": "billing", "client_id": "billing-client" }
    },
    "cause": "malformed_request"
  }
}
```

## sungma.check.unauthenticated_request

| Field of `data` | Type | Holds | Absent or null |
| --- | --- | --- | --- |
| `request.id` | string | The id of the request. | Never |
| `request.received_at` | string | When the request was received. | Never |
| `request.address` | string | The [network address](check-endpoint.md#network-address) the request came from, IPv4 or IPv6, with no port. | Null when there is none |
| `cause` | string | What was wrong with the bearer token, as below. | Never |
| `identity` | string | The identity the token names. | Null unless the issuer signed the token and it names one within its limit |

| `cause` | The bearer token |
| --- | --- |
| `missing` | There is none. |
| `malformed` | It is malformed, or isn't an access token. |
| `badly_signed` | It is badly signed, or another issuer's. |
| `expired` | It has expired. |
| `not_yet_valid` | It isn't valid yet. |
| `for_another_service` | It is meant for another service. |
| `without_sub` | It has no `sub`. |
| `without_client_id` | It has no client id. |
| `past_limit` | Its `sub` or client id is past its limit. |
| `unchecked` | It couldn't be checked, because the issuer's keys can't be had. |

```json
{
  "id": "id-5",
  "type": "sungma.check.unauthenticated_request",
  "schema_version": 1,
  "source": {
    "service": "sungma-check-service",
    "version": "0.1.0",
    "node": "node-1",
    "process": "process-1",
    "run": "id-2"
  },
  "sequence": 1,
  "time": "2027-01-15T08:00:00.25Z",
  "trace_id": "00000000000000000000000000000007",
  "data": {
    "request": {
      "id": "sungma-3",
      "received_at": "2027-01-15T08:00:00.25Z",
      "address": "203.0.113.7"
    },
    "cause": "expired",
    "identity": "mallory"
  }
}
```

## sungma.check.refused_counts

The requests with no event of their own: those over the rate limit, and those without a valid bearer token, or with one that couldn't be checked, that came faster than they could be recorded, were past the [number](check-endpoint.md#settings) that may have an event in one interval, or whose event wasn't recorded. One is recorded at each [count interval](check-endpoint.md#settings) in which there is something to tell.

| Field of `data` | Type | Holds | Absent or null |
| --- | --- | --- | --- |
| `from` | string | The start of the time the counts cover. | Never |
| `to` | string | Its end. | Never |
| `rate_limited` | array | The requests over the rate limit, one entry for each client id. | Never. It may be empty |
| `rate_limited[].client_id` | string | The client id. | Never |
| `rate_limited[].count` | number | How many. | Never |
| `unauthenticated` | array | The others, one entry for each cause and address. | Never. It may be empty |
| `unauthenticated[].cause` | string | A `cause` of [`sungma.check.unauthenticated_request`](#sungmacheckunauthenticated_request). | Never |
| `unauthenticated[].address` | string | The network address. | Null for those counted by cause alone: those with no address, and those past the [number of addresses](check-endpoint.md#settings) counted by name |
| `unauthenticated[].count` | number | How many. | Never |

Counts that couldn't be recorded are told by a later event, whose `from` is no later than theirs was. A store may record an event after the service has stopped waiting for it. The counts of such an event are told again, and a request whose own event it was is counted too.

```json
{
  "id": "id-8",
  "type": "sungma.check.refused_counts",
  "schema_version": 1,
  "source": {
    "service": "sungma-check-service",
    "version": "0.1.0",
    "node": "node-1",
    "process": "process-1",
    "run": "id-2"
  },
  "sequence": 4,
  "time": "2027-01-15T08:01:00.25Z",
  "trace_id": "00000000000000000000000000000007",
  "data": {
    "from": "2027-01-15T08:00:00Z",
    "to": "2027-01-15T08:01:00.25Z",
    "rate_limited": [{ "client_id": "billing-client", "count": 1 }],
    "unauthenticated": [
      { "cause": "missing", "address": "203.0.113.7", "count": 1 },
      { "cause": "missing", "address": null, "count": 1 }
    ]
  }
}
```
