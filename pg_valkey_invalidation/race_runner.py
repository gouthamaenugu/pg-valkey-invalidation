"""Live deterministic races. Run only against disposable PostgreSQL and Redis."""
import hashlib
import json
import os
import threading

from . import lua_scripts as lua, pg_authority as pg
from .resp_client import RespClient

ENGINE = 'redis:6.2-alpine (Redis 6.2.24, Valkey-compatible RESP2/Lua 5.1 semantics)'


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode()


def text(x):
    return x.decode() if isinstance(x, bytes) else x


class Live:
    def __init__(self):
        import psycopg
        self.conn = psycopg.connect(os.environ['PG_DSN'], autocommit=True)
        self.host = os.getenv('REDIS_HOST', 'localhost')
        self.port = int(os.getenv('REDIS_PORT', '6379'))
        self.redis = self.client()
        policy = self.redis.execute('CONFIG', 'GET', 'maxmemory-policy')
        if policy != [b'maxmemory-policy', b'noeviction']:
            raise RuntimeError('Redis maxmemory-policy must be noeviction')
        pg.initialize(self.conn)

    def client(self):
        return RespClient(self.host, self.port)

    def script(self, source, *args, client=None):
        return [text(x) for x in (client or self.redis).execute('EVAL', source, 0, *args)]

    def reset(self):
        self.redis.execute('FLUSHALL')
        self.conn.execute('TRUNCATE kv_data, cache_fence_state')
        self.conn.execute("INSERT INTO cache_fence_state (id,timeline,seq,active_cache_gen,last_opened_timeline,last_opened_seq,last_opened_gen,epoch_bootstrapped) VALUES (1,1,0,'gen0',NULL,NULL,NULL,TRUE)")
        self.epoch = ('1', '0', 'gen0')
        assert pg.reopen(self.conn, self.redis, self.script, self.epoch, []) == 'REOPENED'

    def reopen(self, timeline):
        epoch, cut = pg.bump_and_cut(self.conn, timeline)
        self.epoch = tuple(map(str, epoch))
        assert pg.reopen(self.conn, self.redis, self.script, self.epoch, cut) == 'REOPENED'

    def call(self, script, key='k', *args, epoch=None, client=None):
        return self.script(script, *(epoch or self.epoch), key, *args, client=client)

    def race(self, fenced):
        self.reset()
        pg.write(self.conn, 'k', 'old')
        snap, invalidated = threading.Event(), threading.Event()
        log, result, errors = [], {}, []
        def reader():
            try:
                import psycopg
                with psycopg.connect(os.environ['PG_DSN'], autocommit=True) as conn, self.client() as client:
                    val, ver = pg.snapshot(conn, 'k')
                    log.append('snapshot_taken'); snap.set()
                    if not invalidated.wait(10):
                        raise TimeoutError('invalidation signal')
                    if fenced:
                        result['fill'] = self.call(lua.CONDITIONAL_FILL, 'k', str(ver), val, client=client)[0]
                    else:
                        client.execute('HSET', 'naive:k', 'val', val)
                    log.append('late_fill')
            except BaseException as exc:
                errors.append(exc); snap.set()
        thread = threading.Thread(target=reader)
        thread.start()
        if not snap.wait(10) or errors:
            invalidated.set(); thread.join(10)
            raise RuntimeError('reader failed to take snapshot') from (errors[0] if errors else None)
        try:
            _, ver = pg.write(self.conn, 'k', 'new')
            if fenced:
                assert self.call(lua.ADVANCE_FLOOR, 'k', str(ver))[0] == 'ADVANCED'
            else:
                self.redis.execute('DEL', 'naive:k')
            log.append('invalidation_applied')
        finally:
            invalidated.set()
            thread.join(10)
        if thread.is_alive() or errors:
            raise RuntimeError('reader failed') from (errors[0] if errors else None)
        if fenced:
            read = self.call(lua.GET_FENCED)
            result['read'] = read[1] if read[0] == 'HIT' else None
        else:
            vals = self.redis.execute('HGETALL', 'naive:k')
            result['read'] = text(vals[1]) if vals else None
        result['sequence'] = log
        return result

    def scenarios(self):
        self.reset()
        pg.write(self.conn, 'k', 'v1'); pg.write(self.conn, 'k', 'v2')
        assert self.call(lua.CONDITIONAL_FILL, 'k', '2', 'v2') == ['INSTALLED']
        assert self.call(lua.GET_FENCED)[:2] == ['HIT', 'v2']
        assert self.call(lua.ADVANCE_FLOOR, 'k', '2') == ['ADVANCED', '2']
        assert self.call(lua.ADVANCE_FLOOR, 'k', '1') == ['ADVANCED', '2']
        self.redis.execute('DEL', 'cache:value:k')
        assert self.call(lua.CONDITIONAL_FILL, 'k', '1', 'v1') == ['REJECT_BELOW_FLOOR']
        self.redis.execute('DEL', 'cache:floor:k')
        assert self.call(lua.CONDITIONAL_FILL, 'k', '2', 'v2') == ['REJECT_FLOOR_METADATA_LOST']
        assert self.call(lua.GET_FENCED) == ['REJECT_FLOOR_METADATA_LOST']
        self.reset()
        assert self.call(lua.ADVANCE_FLOOR, 'k', '9007199254740993') == ['ADVANCED', '9007199254740993']
        assert self.call(lua.CONDITIONAL_FILL, 'k', '9007199254740992', 'old') == ['REJECT_BELOW_FLOOR']
        self.reset()
        pg.write(self.conn, 'k', 'v1'); pg.write(self.conn, 'k', 'v2')
        old = self.epoch
        assert self.call(lua.CONDITIONAL_FILL, 'k', '1', 'v1') == ['INSTALLED']
        assert self.call(lua.GET_FENCED, epoch=old)[:2] == ['HIT', 'v1']
        assert self.call(lua.CONDITIONAL_FILL, 'k', '1', 'v1', epoch=old) == ['REJECT_NOT_NEWER']
        assert self.call(lua.ADVANCE_FLOOR, 'k', '1', epoch=old) == ['ADVANCED', '1']
        assert self.script(lua.FENCE_PROMOTION, *old) == ['FENCED']
        assert self.call(lua.GET_FENCED, epoch=old) == ['REJECT_NOT_READY']
        assert self.call(lua.CONDITIONAL_FILL, 'k', '1', 'v1', epoch=old) == ['REJECT_NOT_READY']
        assert self.call(lua.ADVANCE_FLOOR, 'k', '2', epoch=old) == ['REJECT_NOT_READY']
        self.reopen(2)
        assert self.call(lua.GET_FENCED, epoch=old) == ['REJECT_EPOCH']
        assert self.call(lua.CONDITIONAL_FILL, 'k', '1', 'v1', epoch=old) == ['REJECT_EPOCH']
        assert self.call(lua.ADVANCE_FLOOR, 'k', '2', epoch=old) == ['REJECT_EPOCH']
        assert self.call(lua.GET_FENCED) == ['MISS']
        assert self.call(lua.CONDITIONAL_FILL, 'k', '1', 'v1') == ['REJECT_BELOW_FLOOR']
        assert self.call(lua.CONDITIONAL_FILL, 'k', '2', 'v2') == ['INSTALLED']
        # Take a real DB snapshot, pause the reader, and wipe before its fill.
        snapshot_taken, invalidation_applied = threading.Event(), threading.Event()
        wipe_result, errors = [], []
        wipe_epoch = self.epoch
        def paused_reader():
            try:
                import psycopg
                with psycopg.connect(os.environ['PG_DSN'], autocommit=True) as conn, self.client() as client:
                    val, ver = pg.snapshot(conn, 'k')
                    snapshot_taken.set()
                    if not invalidation_applied.wait(10): raise TimeoutError('wipe signal')
                    wipe_result.append(self.call(lua.CONDITIONAL_FILL, 'k', str(ver), val, epoch=wipe_epoch, client=client))
            except BaseException as exc:
                errors.append(exc); snapshot_taken.set()
        reader = threading.Thread(target=paused_reader); reader.start()
        if not snapshot_taken.wait(10) or errors:
            invalidation_applied.set(); reader.join(10)
            raise RuntimeError('wipe reader failed') from (errors[0] if errors else None)
        try:
            self.redis.execute('FLUSHALL')
        finally:
            invalidation_applied.set(); reader.join(10)
        if reader.is_alive() or errors: raise RuntimeError('wipe reader failed') from (errors[0] if errors else None)
        assert wipe_result == [['REJECT_WIPE_MISSING_META']]
        # Restart with a fresh authority generation and seed the database cut.
        self.reopen(2)
        assert self.call(lua.ADVANCE_FLOOR, 'k', '2', epoch=old) == ['REJECT_EPOCH']
        # Delayed delivery has a real window: DB has moved, cache has not.
        self.reset()
        pg.write(self.conn, 'k', 'before')
        assert self.call(lua.CONDITIONAL_FILL, 'k', '1', 'before') == ['INSTALLED']
        pg.write(self.conn, 'k', 'after')
        cache = self.call(lua.GET_FENCED)[1]
        oracle = pg.snapshot(self.conn, 'k')[0]
        assert (cache, oracle) == ('before', 'after')
        assert self.call(lua.ADVANCE_FLOOR, 'k', '2')[0] == 'ADVANCED'
        assert self.call(lua.GET_FENCED) == ['MISS']
        # Negative control: an authority bump before fencing leaves old data readable.
        self.reset()
        pg.write(self.conn, 'k', 'before')
        assert self.call(lua.CONDITIONAL_FILL, 'k', '1', 'before') == ['INSTALLED']
        pg.bump_and_cut(self.conn, 2)
        assert self.call(lua.GET_FENCED)[:2] == ['HIT', 'before']
        return {'fresh_duplicate_eviction_floor_loss': 'PASS', 'uint64_collision': 'PASS',
                'promotion_inherited_v2': 'PASS', 'wipe_restart_old_generation': 'PASS',
                'delayed_invalidation': {'cache_before_delivery': cache, 'postgres_oracle': oracle},
                'bump_before_fence_negative': 'old epoch remains readable'}


def main():
    live = Live()
    naive = [live.race(False) for _ in range(10)]
    fenced = [live.race(True) for _ in range(10)]
    assert sum(x['read'] == 'old' for x in naive) == 10
    assert all(x['fill'] == 'REJECT_BELOW_FLOOR' and x['read'] is None for x in fenced)
    report = {'engine': ENGINE, 'naive': naive, 'fenced': fenced, 'scenarios': live.scenarios()}
    report['report_sha256'] = hashlib.sha256(canonical(report)).hexdigest()
    print(canonical(report).decode())


if __name__ == '__main__':
    main()
