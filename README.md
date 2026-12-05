# S2-RACE: PostgreSQL and Redis invalidation experiment

The runner is destructive: it runs `FLUSHALL` and truncates its PostgreSQL tables. Use only the disposable services in `docker/docker-compose.yml`. The Redis image is `redis:6.2-alpine` (Redis 6.2.24, Valkey-compatible RESP2/Lua 5.1 semantics), not a Valkey server. Compose uses only cached images with pulling disabled.

Offline checks: `PYTHONDONTWRITEBYTECODE=1 python3 -m unittest discover -s tests -v`.

Coordinator live run: `docker compose -f docker/docker-compose.yml run --rm runner`. The last line is a canonical JSON report, with `report_sha256` computed over the canonical report before that field is added. A successful run asserts 10/10 stale naive late fills, zero stale fenced reads, and the listed live scenarios. Remove the disposable stack using the normal Compose lifecycle after inspection.

For joint replay and the deliberately failing sabotage check, see [traces/README.md](traces/README.md). ActionTrace/v1 is the proposed frozen interface in this worktree; compatibility with the independently developed Lean executable has not been verified. This is a required integration gate, not a demonstrated parity result.

The coordinator must hold an exclusive cross-system transition lock and prevent writes and invalidation dispatch throughout fence, authority bump, DB-cut collection and reopen. A Redis-only check cannot authenticate a claimed PostgreSQL epoch; after a complete metadata wipe the coordinator must obtain a new token and unique generation from durable PostgreSQL authority, seed the complete surviving cut, then reopen. If any step fails, leave the cache closed. The integrity guard detects deletion of a floor while its tracking set survives; deletion of the tracking set itself cannot be detected by this scheme. The experiment does not prove safety against arbitrary simultaneous metadata corruption, rollback of authority, uncoordinated writers, or missed invalidations. The delayed invalidation scenario explicitly demonstrates the stale window before delivery.
