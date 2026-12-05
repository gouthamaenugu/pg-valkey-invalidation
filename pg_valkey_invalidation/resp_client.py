"""Small synchronous RESP2 client. A connection is not shared between threads."""
import socket


class RespError(Exception):
    pass


class ProtocolError(RespError):
    pass


def encode_command(*args):
    parts = []
    for arg in args:
        if isinstance(arg, bytes):
            data = arg
        elif isinstance(arg, (str, int)):
            data = str(arg).encode('utf-8')
        else:
            raise TypeError('RESP argument must be bytes, str, or int')
        parts.append(b'$%d\r\n%s\r\n' % (len(data), data))
    return b'*%d\r\n' % len(parts) + b''.join(parts)


def read_response(stream):
    line = stream.readline()
    if not line or not line.endswith(b'\r\n'):
        raise ProtocolError('truncated RESP header')
    kind, payload = line[:1], line[1:-2]
    if kind == b'+':
        return payload
    if kind == b'-':
        raise RespError(payload.decode('utf-8', 'replace'))
    if kind == b':':
        try:
            return int(payload)
        except ValueError as exc:
            raise ProtocolError('invalid integer') from exc
    if kind in (b'$', b'*'):
        try:
            n = int(payload)
        except ValueError as exc:
            raise ProtocolError('invalid length') from exc
        if n == -1:
            return None
        if n < 0:
            raise ProtocolError('invalid negative length')
        if kind == b'*':
            return [read_response(stream) for _ in range(n)]
        data = stream.read(n + 2)
        if len(data) != n + 2 or data[-2:] != b'\r\n':
            raise ProtocolError('truncated bulk string')
        return data[:-2]
    raise ProtocolError('unknown RESP type')


class RespClient:
    def __init__(self, host='localhost', port=6379, password=None, timeout=5):
        self.sock = socket.create_connection((host, port), timeout)
        self.stream = self.sock.makefile('rb')
        if password is not None:
            self.execute('AUTH', password)

    def execute(self, *args):
        self.sock.sendall(encode_command(*args))
        return read_response(self.stream)

    def close(self):
        self.stream.close()
        self.sock.close()

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()
