# PostgreSQL and Redis cache invalidation

[![CI](https://github.com/gouthamaenugu/pg-valkey-invalidation/actions/workflows/ci.yml/badge.svg)](https://github.com/gouthamaenugu/pg-valkey-invalidation/actions/workflows/ci.yml)
[![PyPI](https://img.shields.io/pypi/v/pg-valkey-invalidation.svg)](https://pypi.org/project/pg-valkey-invalidation/)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0_(Pure_Core)-purple.svg)](formal/lean-toolchain)
[![Python 3.12](https://img.shields.io/badge/Python-3.10%2B-3776AB.svg)](pyproject.toml)
[![DOI](https://zenodo.org/badge/github/1485292164.svg)](https://doi.org/10.5281/zenodo.25037117)

This experiment combines a version-floor cache protocol, a PostgreSQL epoch authority, live race scenarios, and a Lean 4 model with joint trace replay. The live runner is destructive: it executes `FLUSHALL` and truncates its PostgreSQL tables. Use only disposable services.

## Protocol Overview

Each key has a version floor. Invalidation advances that floor; a conditional fill below it is rejected, and reads do not return values below it. Cache operations also carry a fenced `(timeline, seq, gen)` epoch. The timeline and sequence identify the authority epoch, and the generation distinguishes cache incarnations. Lua's `cmp_uint` compares canonical unsigned decimal strings by length and lexicographic order, avoiding loss of precision for 64-bit values in Lua numbers.

A coordinator fences Redis, advances the PostgreSQL authority and collects the surviving database cut. Before Redis `REOPEN_EPOCH` can seed the cut and set `READY`, PostgreSQL durably reserves the epoch in a separate committed transaction. The `cache:tracked` set lets the scripts reject operations when a tracked key's floor has disappeared.

## Formal Verification Core

[`formal/`](formal/) uses Pure Core Lean 4 `v4.35.0`, with zero Mathlib or external dependencies (`formal/lake-manifest.json` has `"packages": []`). The compile-time axiom check covers 21 named theorems and 799 declarations across the four model modules; it rejects `sorryAx` and any axiom outside `{propext, Quot.sound, Classical.choice}`. The build treats warnings as errors. The theorem names below are from [`AxiomCheck.lean`](formal/PgValkeyInvalidation/AxiomCheck.lean).

| Theorem | Checked property |
| --- | --- |
| `naive_allows_stale_late_fill` | A naive protocol admits a stale late fill. |
| `protocol_step_preserves_safety` | A protocol step preserves safety. |
| `protocol_preserves_safety` | Protocol execution preserves safety. |
| `stale_late_fill_impossible` | Rejects any late fill carrying an older token, older generation, or version strictly below the delivered invalidation watermark (prior to invalidation delivery, staleness remains bounded by the delivery window). |
| `stale_fill_blocked_after_wipe_recovery` | Wipe recovery blocks a stale fill. |
| `residual_old_token_unreadable` | A value with a residual old token is unreadable. |
| `quiescent_drain_matches_db` | A quiescent drain matches the database. |
| `negative_floor_loss_breaks_safety` | A floor-loss negative fixture breaks safety. |

From the repository root, install elan and build the pinned toolchain and executable:

```sh
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
cd formal
lake build
lake env lean -DwarningAsError=true PgValkeyInvalidation/AxiomCheck.lean
cd ..
```

The library build includes `AxiomCheck`; the explicit second command runs it directly as well.

## Local & Docker Reproduction Commands

Run the offline tests from the repository root:

```sh
python3 -B -m unittest discover -s tests -v
```

The Compose stack uses disposable `postgres:18` and `redis:6.2-alpine` services plus a locally built `fov-patroni:18-4.1.5` runner image (`pull_policy: never`, not published to a public registry). External users can reproduce the exact same live runs directly against stock `postgres:18` and `redis:6.2-alpine` containers with `pip install "psycopg[binary]>=3.2,<4"` (as configured in [`.github/workflows/ci.yml`](.github/workflows/ci.yml)). The runner emits a canonical JSON report, whose `report_sha256` is calculated before that field is added. A successful live run checks 10/10 naive stale late fills, zero stale fenced reads, and its other scenarios:

```sh
docker compose -f docker/docker-compose.yml run --rm runner
docker compose -f docker/docker-compose.yml down
```

For local joint replay, build Lean as above, install `psycopg[binary]>=3.2,<4`, and start disposable PostgreSQL and Redis reachable at the addresses below. Redis must use `maxmemory-policy noeviction`. These commands also destroy data in those services:

```sh
export PG_DSN=postgresql://postgres:postgres@127.0.0.1:5432/postgres
export REDIS_HOST=127.0.0.1 REDIS_PORT=6379
python3 -B -m pg_valkey_invalidation.race_runner
for trace in traces/action_trace.json formal/samples/inherited_v2_promotion.json formal/samples/wipe_floor_loss_late_fill.json; do
  python3 -B -m pg_valkey_invalidation.joint_replay "$trace" --lean formal/.lake/build/bin/pg_valkey_replay_lean
done
# This deliberately altered observation must exit nonzero.
python3 -B -m pg_valkey_invalidation.joint_replay traces/action_trace.json --lean formal/.lake/build/bin/pg_valkey_replay_lean --sabotage
```

To replay using the Compose services, build the Lean executable for the runner container's Linux architecture at `formal/.lake/build/bin/pg_valkey_replay_lean`, then run:

```sh
docker compose -f docker/docker-compose.yml run --rm --entrypoint /opt/patroni/bin/python runner -B -m pg_valkey_invalidation.joint_replay traces/action_trace.json --lean /work/formal/.lake/build/bin/pg_valkey_replay_lean
# Add --sabotage to the same command; it must exit nonzero.
```

See [`traces/README.md`](traces/README.md) for the ActionTrace/v1 interface. `joint_replay` compares the Lean executable against live PostgreSQL and Redis (`LiveReplay`) on each supplied trace, while the in-process `Reference` model is exercised by the offline unit tests; trace replay is a concrete parity gate rather than an exhaustive equivalence proof.

## Scope & Trust Boundaries

The Compose Redis image is `redis:6.2-alpine` (Redis 6.2.24 with Valkey-compatible RESP2/Lua 5.1 semantics), not a Valkey server. The coordinator must hold an exclusive cross-system transition lock and stop writes and invalidation dispatch throughout fencing, the authority bump, database-cut collection, and reopening. PostgreSQL's epoch reservation must commit before Redis becomes `READY`; failure must leave the cache closed. Redis alone cannot authenticate a claimed PostgreSQL epoch.

The tracking-set guard detects a missing floor only while its `cache:tracked` membership survives; loss of the tracking set itself is outside its detection scope. After a complete metadata wipe, recovery requires a new durable authority token and unique generation and must seed the complete surviving cut. The experiment does not establish safety under arbitrary simultaneous metadata corruption, authority rollback, uncoordinated writers, or missed invalidations. The delayed-invalidation scenario demonstrates a stale window before delivery.

## Related Verified Systems

- [`pg-failover-verify`](https://github.com/gouthamaenugu/pg-failover-verify) — Lean 4 verified PG18/Kafka failover CDC reconciler
- [`pg-mcp-governance-guard`](https://github.com/gouthamaenugu/pg-mcp-governance-guard) — Lean 4 verified PostgreSQL 18 SQL capability & governance guard MCP server
- [`geode-diagnostics-mcp`](https://github.com/gouthamaenugu/geode-diagnostics-mcp) — Lean 4 verified partial-member coverage honesty & read-only Apache Geode diagnostics MCP server

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
