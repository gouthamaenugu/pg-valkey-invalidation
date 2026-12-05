import io
import json
import sys
import unittest
from pathlib import Path
from unittest.mock import MagicMock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from pg_valkey_invalidation.model import Model
from pg_valkey_invalidation.joint_replay import Reference, LiveReplay, compare, Divergence
from pg_valkey_invalidation import pg_authority as pg
from pg_valkey_invalidation.resp_client import encode_command, read_response, RespError, ProtocolError
from pg_valkey_invalidation.race_runner import canonical


class RespTests(unittest.TestCase):
    def test_command_binary_and_utf8(self):
        self.assertEqual(encode_command('SET', 'é', b'a\x00b'), b'*3\r\n$3\r\nSET\r\n$2\r\n\xc3\xa9\r\n$3\r\na\x00b\r\n')

    def test_all_types_and_nested(self):
        self.assertEqual(read_response(io.BytesIO(b'*5\r\n+OK\r\n:3\r\n$3\r\nfoo\r\n$-1\r\n*2\r\n:1\r\n$0\r\n\r\n')), [b'OK', 3, b'foo', None, [1, b'']])
        self.assertIsNone(read_response(io.BytesIO(b'*-1\r\n')))
        with self.assertRaises(RespError): read_response(io.BytesIO(b'-ERR no\r\n'))

    def test_truncation_and_invalid(self):
        for wire in (b'', b'+OK\n', b'$3\r\nab', b'$-2\r\n', b':x\r\n', b'?x\r\n', b'*x\r\n', b'$1\r\nx!!'):
            with self.subTest(wire=wire), self.assertRaises(ProtocolError): read_response(io.BytesIO(wire))


class ProtocolTests(unittest.TestCase):
    def setUp(self):
        self.m = Model(); self.e = ('1', '0', 'g0')
        self.assertEqual(self.m.reopen(self.e, []), 'REOPENED')

    def test_late_fill_duplicate_and_eviction(self):
        m, e = self.m, self.e
        self.assertEqual(m.fill(e, 'k', 1, 'old'), 'INSTALLED')
        self.assertEqual(m.fill(e, 'k', 1, 'old'), 'REJECT_NOT_NEWER')
        self.assertEqual(m.advance(e, 'k', 2), 'ADVANCED')
        self.assertEqual(m.advance(e, 'k', 1), 'ADVANCED')
        self.assertEqual(m.get(e, 'k'), ('MISS', None))
        self.assertEqual(m.fill(e, 'k', 1, 'old'), 'REJECT_BELOW_FLOOR')
        self.assertEqual(m.fill(e, 'k', 2, 'new'), 'INSTALLED')
        del m.values['k']
        self.assertEqual(m.fill(e, 'k', 1, 'old'), 'REJECT_BELOW_FLOOR')

    def test_floor_loss_is_fail_closed(self):
        m, e = self.m, self.e
        m.advance(e, 'k', 2); del m.floors['k']
        self.assertEqual(m.fill(e, 'k', 3, 'new'), 'REJECT_FLOOR_METADATA_LOST')
        self.assertEqual(m.advance(e, 'k', 3), 'REJECT_FLOOR_METADATA_LOST')
        self.assertEqual(m.get(e, 'k')[0], 'REJECT_FLOOR_METADATA_LOST')

    def test_inherited_cut_old_epoch_and_wipe(self):
        m, e = self.m, self.e
        m.fill(e, 'k', 1, 'old')
        self.assertEqual(m.fence(e), 'FENCED')
        self.assertEqual(m.get(e, 'k')[0], 'REJECT_NOT_READY')
        n = ('2', '0', 'g1')
        self.assertEqual(m.reopen(n, [('k', 2)]), 'REOPENED')
        self.assertEqual(m.get(n, 'k'), ('MISS', None))
        self.assertEqual(m.fill(e, 'k', 1, 'old'), 'REJECT_EPOCH')
        self.assertEqual(m.advance(e, 'k', 2), 'REJECT_EPOCH')
        self.assertEqual(m.fill(n, 'k', 1, 'old'), 'REJECT_BELOW_FLOOR')
        self.assertEqual(m.fill(n, 'k', 2, 'new'), 'INSTALLED')
        m.wipe()
        self.assertEqual(m.fill(n, 'k', 1, 'old'), 'REJECT_WIPE_MISSING_META')

    def test_negative_unfenced_bump_and_delayed_delivery(self):
        ref = Reference()
        ref.apply({'op':'write', 'value':'before'})
        ref.apply({'op':'fill', 'ver':'1', 'value':'before'})
        observation = ref.apply({'op':'write', 'value':'after'})
        self.assertEqual(observation['readable_val'], 'before')
        observation = ref.apply({'op':'bump', 'timeline':'2', 'gen':'g1'})
        # The old caller can still read because Redis has not been fenced.
        self.assertEqual(ref.cache.get(('1','0','gen0'), 'k'), ('HIT', 'before'))
        self.assertIsNone(observation['readable_val'])

    def test_reused_generation_rejected(self):
        self.m.fence(self.e)
        self.assertEqual(self.m.reopen(('2','0','g0'), []), 'REJECT_REUSED_GENERATION')

    def test_wipe_cannot_reopen_without_new_epoch(self):
        self.m.wipe()
        self.assertEqual(self.m.reopen(self.e, []), 'REJECT_NON_MONOTONIC')
        self.assertEqual(self.m.get(self.e, 'k'), ('REJECT_WIPE_MISSING_META', None))
        self.assertEqual(self.m.fill(self.e, 'k', 1, 'v'), 'REJECT_WIPE_MISSING_META')
        self.assertEqual(self.m.reopen(('2', '0', 'g0'), []), 'REJECT_REUSED_GENERATION')
        self.assertEqual(self.m.reopen(('2', '0', 'g1'), []), 'REOPENED')

    def test_uint64_precision_and_order(self):
        m, e = self.m, self.e
        self.assertEqual(float(9007199254740992), float(9007199254740993))
        m.advance(e, 'k', '9007199254740993')
        self.assertEqual(m.fill(e, 'k', '9007199254740992', 'bad'), 'REJECT_BELOW_FLOOR')
        self.assertEqual(m.floors['k'], 9007199254740993)

    def test_reopen_requires_fence_and_monotonic(self):
        self.assertEqual(self.m.reopen(('2','0','g1'), []), 'REJECT_NOT_FENCED')
        self.m.fence(self.e)
        self.assertEqual(self.m.reopen(self.e, []), 'REJECT_NON_MONOTONIC')


class ParityTests(unittest.TestCase):
    def test_frozen_trace(self):
        trace = json.loads((Path(__file__).resolve().parent.parent / 'traces' / 'action_trace.json').read_text())
        r = Reference(); results = [r.apply(s) for s in trace['steps']]
        self.assertEqual(results[5]['decision'], 'REJECT_BELOW_FLOOR')
        self.assertEqual(results[19]['decision'], 'REJECT_FLOOR_METADATA_LOST')
        self.assertEqual(results[-1]['decision'], 'REJECT_BELOW_FLOOR')
        self.assertEqual((results[1]['decision'], results[1]['readable_val'], results[1]['floor_ver']), ('INSTALLED', 'v1', '1'))
        self.assertEqual((results[12]['decision'], results[12]['auth_timeline'], results[12]['floor_ver']), ('REOPENED', '2', '2'))
        self.assertEqual((results[23]['decision'], results[23]['auth_seq'], results[23]['cache_gen']), ('REOPENED', '1', 'gen2'))
        bad = [dict(x) for x in results]; bad[10]['readable_val'] = 'sabotaged'
        with self.assertRaisesRegex(Divergence, 'step 10 field readable_val'): compare(results, bad)
        with self.assertRaises(Divergence): compare(results, results[:-1])
        missing = [dict(x) for x in results]; del missing[0]['auth_seq']
        with self.assertRaises(Divergence): compare(results, missing)

    def test_canonical(self):
        self.assertEqual(canonical({'z': 1, 'a': 'é'}), b'{"a":"\\u00e9","z":1}')

    def test_live_bump_requires_updated_row(self):
        replay = LiveReplay.__new__(LiveReplay)
        replay.live = MagicMock()
        replay.live.epoch = ('1', '0', 'gen0')
        replay.live.conn.execute.return_value.rowcount = 0
        with self.assertRaisesRegex(Divergence, 'authority bump'):
            replay.apply({'op': 'bump', 'timeline': '2', 'gen': 'gen1'})
        self.assertEqual(replay.live.epoch, ('1', '0', 'gen0'))

    def test_live_ready_requires_matching_authority(self):
        replay = LiveReplay.__new__(LiveReplay)
        replay.live = live = MagicMock()
        live.epoch = ('1', '0', 'gen0')
        live.call.return_value = ['MISS']
        live.conn.execute.return_value.fetchone.return_value = (1, 0, 'gen0')
        live.redis.execute.side_effect = lambda *args: {
            'HGET': b'READY', 'HMGET': [b'1', b'0', b'wrong'], 'DEL': 0
        }[args[0]]
        with self.assertRaisesRegex(Divergence, 'metadata disagrees'):
            replay.apply({'op': 'evict'})

    def test_live_observes_database_even_when_caller_epoch_differs(self):
        replay = LiveReplay.__new__(LiveReplay)
        replay.live = live = MagicMock()
        live.epoch = ('1', '0', 'gen0')
        live.call.return_value = ['MISS']
        live.conn.execute.return_value.fetchone.return_value = (2, 3, 'gen2')
        live.redis.execute.side_effect = lambda *args: {
            'HGET': b'REBUILDING', 'GET': None, 'DEL': 0
        }[args[0]]
        observed = replay.apply({'op': 'evict'})
        self.assertEqual((observed['auth_timeline'], observed['auth_seq'], observed['cache_gen']), ('2', '3', 'gen2'))

    def test_durable_reopen_guard_after_wipe(self):
        conn, redis, script = MagicMock(), MagicMock(), MagicMock()
        redis.execute.return_value = None
        conn.info.transaction_status = 0
        conn.execute.return_value.fetchone.return_value = (1, 0, 'gen0', 1, 0, 'gen0', False)
        self.assertEqual(pg.reopen(conn, redis, script, ('1', '0', 'gen0'), []), 'REJECT_NON_MONOTONIC')
        script.assert_not_called()
        conn.execute.return_value.fetchone.return_value = (2, 0, 'gen0', 1, 0, 'gen0', False)
        self.assertEqual(pg.reopen(conn, redis, script, ('2', '0', 'gen0'), []), 'REJECT_REUSED_GENERATION')
        script.assert_not_called()
        conn.execute.return_value.fetchone.return_value = (2, 0, 'gen1', 1, 0, 'gen0', False)
        conn.execute.return_value.rowcount = 1
        script.return_value = ['REOPENED']
        self.assertEqual(pg.reopen(conn, redis, script, ('2', '0', 'gen1'), [('k', 2)]), 'REOPENED')
        update_sql, update_args = conn.execute.call_args.args
        self.assertIn('last_opened_timeline', update_sql)
        self.assertEqual(update_args, ('2', '0', 'gen1'))


    def test_unfenced_split_rejects_unrelated_ready_metadata(self):
        replay = LiveReplay.__new__(LiveReplay)
        replay.live = live = MagicMock()
        live.epoch = ('1', '0', 'gen0')
        live.call.return_value = ['MISS']
        live.conn.execute.return_value.rowcount = 1
        live.conn.execute.return_value.fetchone.side_effect = [(1, 0, 'gen0'), (2, 0, 'gen1'), (2, 0, 'gen1'), (3, 0, 'gen2')]
        meta = [b'1', b'0', b'gen0']
        live.redis.execute.side_effect = lambda *args: {
            'HGET': b'READY', 'HMGET': meta, 'GET': None, 'DEL': 0
        }[args[0]]
        replay.apply({'op': 'bump', 'timeline': '2', 'gen': 'gen1'})
        meta[:] = [b'999', b'888', b'unrelated']
        with self.assertRaisesRegex(Divergence, 'split READY metadata'):
            replay.apply({'op': 'evict'})
        with self.assertRaisesRegex(Divergence, 'split READY metadata'):
            replay.apply({'op': 'bump', 'timeline': '3', 'gen': 'gen2'})

    def test_first_unfenced_bump_rejects_preexisting_unrelated_ready_metadata(self):
        replay = LiveReplay.__new__(LiveReplay)
        replay.live = live = MagicMock()
        live.epoch = ('1', '0', 'gen0')
        live.conn.execute.return_value.fetchone.return_value = (1, 0, 'gen0')
        live.redis.execute.side_effect = lambda *args: {
            'HGET': b'READY', 'HMGET': [b'999', b'888', b'unrelated']
        }[args[0]]
        with self.assertRaisesRegex(Divergence, 'before bump'):
            replay.apply({'op': 'bump', 'timeline': '2', 'gen': 'gen1'})

    def test_reopen_commit_failure_and_nested_transaction_never_call_script(self):
        conn, redis, script = MagicMock(), MagicMock(), MagicMock()
        conn.info.transaction_status = 0
        conn.execute.return_value.fetchone.return_value = (2, 0, 'gen1', 1, 0, 'gen0', False)
        conn.execute.return_value.rowcount = 1
        redis.execute.return_value = None
        conn.transaction.return_value.__exit__.side_effect = RuntimeError('commit failed')
        with self.assertRaisesRegex(RuntimeError, 'commit failed'):
            pg.reopen(conn, redis, script, ('2', '0', 'gen1'), [])
        script.assert_not_called()
        conn.info.transaction_status = 2
        with self.assertRaisesRegex(RuntimeError, 'idle'):
            pg.reopen(conn, redis, script, ('2', '0', 'gen1'), [])
        script.assert_not_called()

    def test_reopen_burns_epoch_before_redis_failure(self):
        for failure in ('before', 'during'):
            with self.subTest(failure=failure):
                conn, redis, script = MagicMock(), MagicMock(), MagicMock()
                conn.info.transaction_status = 0
                redis.execute.return_value = None
                row = [2, 0, 'gen1', 1, 0, 'gen0', False]
                pending = []
                def execute(sql, *params):
                    cursor = MagicMock()
                    if sql.lstrip().startswith('SELECT'):
                        cursor.fetchone.return_value = tuple(row)
                    else:
                        pending[:] = params[0]
                        cursor.rowcount = 1
                    return cursor
                conn.execute.side_effect = execute
                def commit(*args):
                    if pending:
                        row[3:7] = [int(pending[0]), int(pending[1]), pending[2], False]
                        pending.clear()
                    return False
                conn.transaction.return_value.__exit__.side_effect = commit
                redis_ready = []
                def fail(*args):
                    self.assertEqual(row[3:7], [2, 0, 'gen1', False])
                    if failure == 'during':
                        redis_ready.append(True)  # Redis may have opened before the response was lost.
                    raise RuntimeError('crash ' + failure)
                script.side_effect = fail
                with self.assertRaisesRegex(RuntimeError, 'crash'):
                    pg.reopen(conn, redis, script, ('2', '0', 'gen1'), [])
                redis_ready.clear()  # Wipe after either interruption.
                script.reset_mock()
                self.assertEqual(pg.reopen(conn, redis, script, ('2', '0', 'gen1'), []), 'REJECT_NON_MONOTONIC')
                script.assert_not_called()

    def test_unknown_migrated_epoch_requires_bump(self):
        conn, redis, script = MagicMock(), MagicMock(), MagicMock()
        conn.info.transaction_status = 0
        redis.execute.return_value = None
        conn.execute.return_value.fetchone.return_value = (1, 0, 'gen0', None, None, None, False)
        self.assertEqual(pg.reopen(conn, redis, script, ('1', '0', 'gen0'), []), 'REJECT_NON_MONOTONIC')
        script.assert_not_called()
        conn.execute.reset_mock()
        conn.execute.return_value.fetchone.return_value = (1, 0, 'gen0', None, False)
        conn.execute.return_value.fetchall.return_value = []
        epoch, cut = pg.bump_and_cut(conn, 2)
        self.assertEqual(epoch[:2], (2, 0))
        self.assertEqual(cut, [])
        self.assertTrue(any('SET last_opened_timeline' in call.args[0] and call.args[1] == (1, 0, 'gen0') for call in conn.execute.call_args_list))
        conn.execute.return_value.fetchone.return_value = (*epoch, 1, 0, 'gen0', False)
        conn.execute.return_value.rowcount = 1
        script.return_value = ['REOPENED']
        self.assertEqual(pg.reopen(conn, redis, script, epoch, cut), 'REOPENED')


if __name__ == '__main__': unittest.main()
