"""PostgreSQL authority. Epoch transitions require external serialization.

The coordinator must stop/serialize DB writes and invalidation dispatch while
fencing, bumping, taking the cut, and reopening; Redis and PG cannot commit as
one transaction. A failed reopen leaves the cache unavailable, not safe to use.
"""
import uuid

SCHEMA = '''
CREATE TABLE IF NOT EXISTS kv_data (k TEXT PRIMARY KEY, val TEXT NOT NULL, ver BIGINT NOT NULL CHECK (ver >= 0));
CREATE TABLE IF NOT EXISTS cache_fence_state (id INT PRIMARY KEY CHECK (id = 1), timeline BIGINT NOT NULL CHECK (timeline >= 0), seq BIGINT NOT NULL CHECK (seq >= 0), active_cache_gen TEXT NOT NULL, epoch_bootstrapped BOOLEAN NOT NULL DEFAULT FALSE);
ALTER TABLE cache_fence_state ADD COLUMN IF NOT EXISTS last_opened_timeline BIGINT;
ALTER TABLE cache_fence_state ADD COLUMN IF NOT EXISTS last_opened_seq BIGINT;
ALTER TABLE cache_fence_state ADD COLUMN IF NOT EXISTS last_opened_gen TEXT;
ALTER TABLE cache_fence_state ADD COLUMN IF NOT EXISTS epoch_bootstrapped BOOLEAN NOT NULL DEFAULT FALSE;
UPDATE cache_fence_state SET last_opened_timeline=timeline, last_opened_seq=seq,
    last_opened_gen=active_cache_gen WHERE last_opened_timeline IS NULL AND NOT epoch_bootstrapped;
'''


def initialize(conn):
    with conn.transaction():
        conn.execute(SCHEMA)
        conn.execute("INSERT INTO cache_fence_state (id,timeline,seq,active_cache_gen,last_opened_timeline,last_opened_seq,last_opened_gen,epoch_bootstrapped) VALUES (1,1,0,%s,NULL,NULL,NULL,TRUE) ON CONFLICT DO NOTHING", (uuid.uuid4().hex,))


def state(conn):
    return conn.execute('SELECT timeline,seq,active_cache_gen FROM cache_fence_state WHERE id=1').fetchone()


def reopen(conn, redis, script, epoch, cut):
    """Open the current authority epoch under the coordinator's external lock."""
    from . import lua_scripts as lua
    epoch = tuple(map(str, epoch))
    # A nested transaction is only a savepoint and cannot make the reservation durable.
    if conn.info.transaction_status != 0:  # psycopg TransactionStatus.IDLE
        raise RuntimeError('reopen requires an idle PostgreSQL connection')
    with conn.transaction():
        row = conn.execute('''SELECT timeline,seq,active_cache_gen,
            last_opened_timeline,last_opened_seq,last_opened_gen,epoch_bootstrapped
            FROM cache_fence_state WHERE id=1 FOR UPDATE''').fetchone()
        if row is None or tuple(map(str, row[:3])) != epoch:
            raise RuntimeError('reopen epoch differs from PostgreSQL authority')
        status = redis.execute('HGET', 'cache:meta', 'status')
        if status not in (None, b'REBUILDING', 'REBUILDING'):
            return 'REJECT_NOT_FENCED'
        last_t, last_s, last_gen, is_fresh_boot = row[3:7]
        if last_t is None:
            if not is_fresh_boot:
                return 'REJECT_NON_MONOTONIC'
        else:
            if (int(epoch[0]), int(epoch[1])) <= (last_t, last_s):
                return 'REJECT_NON_MONOTONIC'
            if epoch[2] == last_gen:
                return 'REJECT_REUSED_GENERATION'
        cur = conn.execute('''UPDATE cache_fence_state SET last_opened_timeline=%s,
            last_opened_seq=%s,last_opened_gen=%s,epoch_bootstrapped=FALSE WHERE id=1''', epoch)
        if cur.rowcount != 1:
            raise RuntimeError('failed to reserve reopened epoch')
    args = [item for key, ver in cut for item in (key, str(ver))]
    return script(lua.REOPEN_EPOCH, *epoch, *args)[0]


def snapshot(conn, key):
    return conn.execute('SELECT val,ver FROM kv_data WHERE k=%s', (key,)).fetchone()


def write(conn, key, value):
    with conn.transaction():
        return conn.execute('''INSERT INTO kv_data VALUES (%s,%s,1)
            ON CONFLICT (k) DO UPDATE SET val=EXCLUDED.val,ver=kv_data.ver+1
            RETURNING val,ver''', (key, value)).fetchone()


def bump_and_cut(conn, timeline):
    """Advance lexicographically and capture the surviving cut transactionally.

    Caller must already have fenced Redis and excluded concurrent writers.
    Timeline must come from the actual promotion authority, not client input.
    """
    with conn.transaction():
        old_t, old_s, old_gen, last_t, is_fresh_boot = conn.execute('SELECT timeline,seq,active_cache_gen,last_opened_timeline,epoch_bootstrapped FROM cache_fence_state WHERE id=1 FOR UPDATE').fetchone()
        if timeline < old_t:
            raise ValueError('timeline regressed')
        if last_t is None and not is_fresh_boot:
            conn.execute('UPDATE cache_fence_state SET last_opened_timeline=%s,last_opened_seq=%s,last_opened_gen=%s WHERE id=1', (old_t, old_s, old_gen))
        seq = old_s + 1 if timeline == old_t else 0
        gen = uuid.uuid4().hex
        conn.execute('UPDATE cache_fence_state SET timeline=%s,seq=%s,active_cache_gen=%s WHERE id=1', (timeline, seq, gen))
        cut = conn.execute('SELECT k,ver FROM kv_data ORDER BY k').fetchall()
    return (timeline, seq, gen), cut
