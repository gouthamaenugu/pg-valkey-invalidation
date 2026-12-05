# ActionTrace/v1 interface

Input is one JSON object on standard input: `{"schema":"ActionTrace/v1","steps":[...]}`. The Lean executable must emit a JSON array, one object per action, on standard output. Each object must contain exactly the comparable fields `decision`, `return_val`, `readable_val`, `floor_ver`, `auth_timeline`, `auth_seq`, `cache_gen`, `meta_status`; absent values are JSON null and decimal numbers are strings. Any diagnostic belongs on standard error. The first divergent field exits nonzero. The initial DB is empty and authority/cache are READY at `(1,0,gen0)`. Omitted `key` is `k`, omitted `epoch` means current authority. Operations and decision strings are defined by `Reference.apply` and the frozen trace. `bump` deliberately does not fence or reopen; it models a separate authority operation. `reopen` seeds floors from the DB cut. An explicit `epoch` is a three-string array. Each observation is made after the action, for its key, under the current authority.

Run after merging an independently built Lean executable implementing this contract:

```
docker compose -f docker/docker-compose.yml run --rm --entrypoint /opt/patroni/bin/python runner -m pg_valkey_invalidation.joint_replay traces/action_trace.json --lean /work/path/to/pg_valkey_replay_lean
# Same command with --sabotage MUST exit nonzero.
```

The executable must be available inside the container; the example path is a placeholder. No compatibility with an uninspected Lean executable is claimed.
