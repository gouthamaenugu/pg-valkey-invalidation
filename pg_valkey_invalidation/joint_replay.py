"""ActionTrace v1 JSON-lines parity protocol; see traces/README.md."""
import argparse
import json
import subprocess
import sys

from .model import Model
from .race_runner import Live, text
from . import lua_scripts as lua, pg_authority as pg

FIELDS = ('decision', 'return_val', 'readable_val', 'floor_ver', 'auth_timeline',
          'auth_seq', 'cache_gen', 'meta_status')


class Divergence(AssertionError):
    pass


def compare(expected, actual):
    if len(expected) != len(actual):
        raise Divergence('step count differs: %d != %d' % (len(expected), len(actual)))
    for i, (a, b) in enumerate(zip(expected, actual)):
        for field in FIELDS:
            if field not in a or field not in b or a[field] != b[field]:
                raise Divergence('step %d field %s: lean=%r live=%r' % (i, field, a.get(field), b.get(field)))


class Reference:
    def __init__(self):
        self.cache = Model()
        self.epoch = ('1', '0', 'gen0')
        self.db = {}
        self.cache.reopen(self.epoch, [])

    def apply(self, step):
        op = step['op']; k = step.get('key', 'k'); e = tuple(step.get('epoch', self.epoch))
        ret = None
        if op == 'write':
            ver = self.db.get(k, (None, 0))[1] + 1
            self.db[k] = (step['value'], ver); decision = 'WROTE'; ret = step['value']
        elif op == 'fill':
            decision = self.cache.fill(e, k, step['ver'], step['value'])
        elif op == 'invalidate':
            decision = self.cache.advance(e, k, step['ver'])
        elif op == 'read':
            decision, ret = self.cache.get(e, k)
        elif op == 'fence':
            decision = self.cache.fence(e)
        elif op == 'bump':
            t = int(step['timeline']); old_t, old_s = map(int, self.epoch[:2])
            if t < old_t: raise ValueError('timeline regressed')
            self.epoch = (str(t), str(old_s + 1 if t == old_t else 0), step['gen']); decision = 'BUMPED'
        elif op == 'reopen':
            decision = self.cache.reopen(self.epoch, [(key, v[1]) for key, v in self.db.items()])
        elif op == 'evict':
            self.cache.values.pop(k, None); decision = 'EVICTED'
        elif op == 'delete_floor':
            self.cache.floors.pop(k, None); decision = 'DELETED_FLOOR'
        elif op == 'wipe':
            self.cache.wipe(); decision = 'WIPED'
        else: raise ValueError('unknown operation: ' + op)
        _, readable = self.cache.get(self.epoch, k)
        return dict(decision=decision, return_val=ret, readable_val=readable,
                    floor_ver=str(self.cache.floors[k]) if k in self.cache.floors else None,
                    auth_timeline=self.epoch[0], auth_seq=self.epoch[1], cache_gen=self.epoch[2],
                    meta_status=self.cache.meta[3] if self.cache.meta else None)


class LiveReplay:
    def __init__(self):
        self.live = Live(); self.live.reset()
        self.expected_ready_meta = None

    def apply(self, step):
        l = self.live; op = step['op']; k = step.get('key', 'k'); e = tuple(step.get('epoch', l.epoch)); ret = None
        if op == 'write':
            ret, _ = pg.write(l.conn, k, step['value']); decision = 'WROTE'
        elif op == 'fill': decision = l.call(lua.CONDITIONAL_FILL, k, step['ver'], step['value'], epoch=e)[0]
        elif op == 'invalidate': decision = l.call(lua.ADVANCE_FLOOR, k, step['ver'], epoch=e)[0]
        elif op == 'read':
            result = l.call(lua.GET_FENCED, k, epoch=e); decision = result[0]; ret = result[1] if decision == 'HIT' else None
        elif op == 'fence':
            decision = l.script(lua.FENCE_PROMOTION, *e)[0]
            if decision == 'FENCED': self.expected_ready_meta = None
        elif op == 'bump':
            # Deterministic generation makes identical trace observations possible.
            pre_status = text(l.redis.execute('HGET', 'cache:meta', 'status'))
            expected_ready_meta = (tuple(map(text, l.redis.execute('HMGET', 'cache:meta', 'timeline', 'seq', 'gen')))
                                   if pre_status == 'READY' else None)
            previous_ready_meta = getattr(self, 'expected_ready_meta', None)
            if expected_ready_meta is not None:
                if previous_ready_meta is None:
                    pre_auth = pg.state(l.conn)
                    if pre_auth is None or expected_ready_meta != tuple(map(str, pre_auth)):
                        raise Divergence('READY Redis metadata disagrees with PostgreSQL authority before bump')
                elif expected_ready_meta != previous_ready_meta:
                    raise Divergence('unfenced split READY metadata changed before bump')
            t = int(step['timeline']); old_t, old_s = map(int, l.epoch[:2])
            if t < old_t: raise ValueError('timeline regressed')
            epoch = (str(t), str(old_s + 1 if t == old_t else 0), step['gen'])
            cur = l.conn.execute('UPDATE cache_fence_state SET timeline=%s,seq=%s,active_cache_gen=%s WHERE id=1', epoch)
            if cur.rowcount != 1: raise Divergence('authority bump did not update exactly one row')
            l.epoch = epoch; decision = 'BUMPED'
            if pre_status == 'READY': self.expected_ready_meta = expected_ready_meta
        elif op == 'reopen':
            cut = l.conn.execute('SELECT k,ver FROM kv_data ORDER BY k').fetchall()
            decision = pg.reopen(l.conn, l.redis, l.script, l.epoch, cut)
            if decision == 'REOPENED': self.expected_ready_meta = None
        elif op == 'evict': l.redis.execute('DEL', 'cache:value:' + k); decision = 'EVICTED'
        elif op == 'delete_floor': l.redis.execute('DEL', 'cache:floor:' + k); decision = 'DELETED_FLOOR'
        elif op == 'wipe':
            l.redis.execute('FLUSHALL'); decision = 'WIPED'
            self.expected_ready_meta = None
        else: raise ValueError('unknown operation: ' + op)
        r = l.call(lua.GET_FENCED, k)
        authority = pg.state(l.conn)
        if authority is None: raise Divergence('PostgreSQL authority row missing')
        authority = tuple(map(str, authority))
        status = text(l.redis.execute('HGET', 'cache:meta', 'status'))
        if status == 'READY':
            meta = tuple(map(text, l.redis.execute('HMGET', 'cache:meta', 'timeline', 'seq', 'gen')))
            if getattr(self, 'expected_ready_meta', None) is not None:
                if meta != self.expected_ready_meta or meta == authority:
                    raise Divergence('unfenced split READY metadata changed or matches PostgreSQL authority')
            elif meta != authority:
                raise Divergence('READY Redis metadata disagrees with PostgreSQL authority')
        return dict(decision=decision, return_val=ret, readable_val=r[1] if r[0] == 'HIT' else None,
                    floor_ver=text(l.redis.execute('GET', 'cache:floor:' + k)), auth_timeline=authority[0],
                    auth_seq=authority[1], cache_gen=authority[2], meta_status=status)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('trace'); p.add_argument('--lean', required=True)
    p.add_argument('--sabotage', action='store_true', help='deliberately alter a Lean observation; must exit nonzero')
    args = p.parse_args()
    with open(args.trace, encoding='utf-8') as f: trace = json.load(f)
    if trace.get('schema') != 'ActionTrace/v1' or not isinstance(trace.get('steps'), list):
        raise ValueError('expected ActionTrace/v1')
    proc = subprocess.run([args.lean], input=json.dumps(trace), text=True, capture_output=True, check=True)
    expected = json.loads(proc.stdout)
    if not isinstance(expected, list): raise ValueError('Lean output must be an array')
    if args.sabotage:
        if not expected: raise ValueError('cannot sabotage empty trace')
        expected[0]['decision'] = 'SABOTAGED'
    live = LiveReplay()
    if len(expected) != len(trace['steps']):
        raise Divergence('step count differs: %d != %d' % (len(expected), len(trace['steps'])))
    for i, step in enumerate(trace['steps']):
        actual = live.apply(step)
        for field in FIELDS:
            if field not in expected[i] or field not in actual or expected[i][field] != actual[field]:
                raise Divergence('step %d field %s: lean=%r live=%r' % (i, field, expected[i].get(field), actual.get(field)))
    print('PARITY PASS: %d steps' % len(trace['steps']))


if __name__ == '__main__':
    try: main()
    except (Divergence, ValueError, subprocess.SubprocessError, OSError) as exc:
        print('PARITY FAIL: %s' % exc, file=sys.stderr); sys.exit(1)
