# pg-valkey-invalidation

Formal safety proof (Lean 4 `v4.35.0`, pure core) and reproducible Docker PostgreSQL 18 + Valkey/Redis race reproducer for the version-floor + fenced-epoch cache invalidation protocol solving the stale late-fill race after snapshot read.
