"""Independent in-process reference for the cache protocol."""
class Model:
    def __init__(self):
        self.meta = None
        self.last_opened = None
        self.floors = {}
        self.tracked = set()
        self.values = {}

    def check(self, epoch):
        if self.meta is None:
            return 'REJECT_WIPE_MISSING_META'
        if self.meta[3] != 'READY':
            return 'REJECT_NOT_READY'
        if self.meta[:3] != tuple(epoch):
            return 'REJECT_EPOCH'

    def integrity(self, key):
        if key in self.tracked and key not in self.floors:
            return 'REJECT_FLOOR_METADATA_LOST'

    def reopen(self, epoch, cut):
        epoch = tuple(epoch)
        if self.meta and self.meta[3] != 'REBUILDING':
            return 'REJECT_NOT_FENCED'
        if self.last_opened and tuple(map(int, epoch[:2])) <= tuple(map(int, self.last_opened[:2])):
            return 'REJECT_NON_MONOTONIC'
        if self.last_opened and self.last_opened[2] == epoch[2]:
            return 'REJECT_REUSED_GENERATION'
        self.floors = {k: int(v) for k, v in cut}
        self.tracked = set(self.floors)
        self.meta = (*epoch, 'READY')
        self.last_opened = epoch
        return 'REOPENED'

    def fence(self, epoch):
        err = self.check(epoch)
        if err:
            return err
        self.meta = (*self.meta[:3], 'REBUILDING')
        return 'FENCED'

    def get(self, epoch, key):
        err = self.check(epoch) or self.integrity(key)
        if err:
            return err, None
        entry = self.values.get(key)
        if not entry or entry[:3] != tuple(epoch) or entry[3] < self.floors.get(key, 0):
            return 'MISS', None
        return 'HIT', entry[4]

    def advance(self, epoch, key, version):
        err = self.check(epoch) or self.integrity(key)
        if err:
            return err
        v = int(version)
        self.floors[key] = max(v, self.floors.get(key, 0))
        self.tracked.add(key)
        if key in self.values and self.values[key][3] < self.floors[key]:
            del self.values[key]
        return 'ADVANCED'

    def fill(self, epoch, key, version, value):
        err = self.check(epoch) or self.integrity(key)
        if err:
            return err
        v = int(version)
        if key in self.floors and v < self.floors[key]:
            return 'REJECT_BELOW_FLOOR'
        old = self.values.get(key)
        if old and old[:3] == tuple(epoch) and v <= old[3]:
            return 'REJECT_NOT_NEWER'
        if key not in self.floors:
            self.floors[key] = v
            self.tracked.add(key)
        self.values[key] = (*epoch, v, value)
        return 'INSTALLED'

    def wipe(self):
        self.meta = None
        self.values.clear()
        self.floors.clear()
        self.tracked.clear()
