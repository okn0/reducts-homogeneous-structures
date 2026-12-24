"""Cones, components and directed reachability on finite label sets.

Run without -O. Faces are bits. The program uses all two-colour
input diagrams for (d,N)=(2,5),(3,5). No dependencies or files.
"""
from itertools import combinations
from functools import lru_cache


def submasks(bound):
    t = bound
    while t:
        yield t
        t = (t-1) & bound
    yield 0


def bits(mask):
    while mask:
        pivot = mask & -mask
        yield pivot
        mask ^= pivot


def faces(v, d):
    return tuple(sum(c) for c in combinations(bits(v), d))


def graphs(v):
    e = faces(v, 2)
    for mask in range(1 << len(e)):
        edges = {x for i, x in enumerate(e) if mask >> i & 1}
        if any(all(t in edges for t in faces(u, 2)) for u in faces(v, 3)):
            continue
        comp = v & -v
        while True:
            old = comp
            for x in edges:
                if x & comp:
                    comp |= x
            if old == comp:
                break
        if comp == v:
            yield edges


class Engine:
    def __init__(self, d, n):
        self.n, self.d = n, d
        self.v = (1 << n)-1
        self.ff = faces(self.v, d)
        self.full = (1 << len(self.ff))-1
        self.idx = {f: 1 << k for k, f in enumerate(self.ff)}
        self.within = [sum(self.idx[x] for x in faces(u, d))
                       for u in range(1 << n)]
        self.joints = [self.within[u] for u in faces(self.v, d+1)]
        self.forbidden = [self.within[u] for u in faces(self.v, d+2)]
        self.rules = {}
        for t in self.ff:
            tests = []
            for c in faces(self.v, d-1):
                required = sum(self.idx[c | x] for x in bits(t & ~c))
                if not required & self.idx[t]:
                    tests.append(required)
            self.rules[self.idx[t]] = tests
        self.cones = {}
        self.models = []
        for u in submasks(self.v):
            for c in faces(u, d-1):
                v = u ^ c
                if not v:
                    continue
                for e in graphs(v):
                    new = sum(self.idx[c | x] for x in bits(v))
                    new += sum(self.idx[(c ^ a) | xy] for a in bits(c) for xy in e)
                    self.models.append((u, c, e, new))
                    assert all(new & k != k for k in self.forbidden)
                    assert self.components(new) == frozenset({new})
                    if new in self.cones:
                        assert self.cones[new] == u
                    self.cones[new] = u
                    # Recover the graph by the pair shadow and removal
                    # of any d-1 universal vertices.
                    shadow = set()
                    for f in faces(u, d):
                        if self.idx[f] & new:
                            shadow.update(faces(f, 2))
                    universal = sum(a for a in bits(u) if all(
                        (a | b) in shadow for b in bits(u ^ a)))
                    assert universal & c == c
                    assert {xy for xy in shadow if xy & c == 0} == e

    @lru_cache(None)
    def components(self, r):
        groups = []
        available = [s for s in self.joints if r & s == s]
        while r:
            part = r & -r
            while True:
                old = part
                for j in available:
                    if part & j:
                        part |= j
                if old == part:
                    break
            groups.append(part)
            r ^= part
        return frozenset(groups)

    @lru_cache(None)
    def legal(self, r, d):
        if r & d:
            return False
        for a, b in ((r, d), (d, r)):
            for t in bits(b):
                if any(a & spokes == spokes for spokes in self.rules[t]):
                    return False
        return True

    @lru_cache(None)
    def moves(self, r):
        out = []
        for p, u in self.cones.items():
            if self.legal(r, self.within[u]):
                assert self.components(r | p) == self.components(r) | {p}
                assert all((r & k == k) == ((r | p) & k == k) for k in self.forbidden)
                out.append((p, u))
        return tuple(out)

    def directed(self, r, d):
        reached = {r}
        stack = [r]
        while stack:
            old = stack.pop()
            for p, u in self.moves(old):
                if self.within[u] & ~d:
                    continue
                target = old | p
                if target in reached:
                    continue
                reached.add(target)
                stack.append(target)
        return reached

    def greedy(self, r, d, t, reverse):
        old = self.components(r)
        new = self.components(t)
        if not old <= new:
            return False
        extra = sorted(new-old, reverse=reverse)
        if any(p not in self.cones or self.within[self.cones[p]] & ~d for p in extra):
            return False
        while extra:
            for p in extra:
                if self.legal(t ^ p, self.within[self.cones[p]]):
                    t ^= p
                    extra.remove(p)
                    break
            else:
                return False
        return t == r

    def check(self):
        total = yes = transitions = 0
        restricted = {}
        for r in submasks(self.full):
            for p, u in self.moves(r):
                transitions += 1
                for v in submasks(self.v):
                    src = self.within[v] & r
                    own = self.within[u & v]
                    key = (src, own)
                    if key not in restricted:
                        restricted[key] = self.directed(src, own)
                    assert (r | p) & self.within[v] in restricted[key]
            for d in submasks(self.full ^ r):
                if not self.legal(r, d):
                    continue
                answer = self.directed(r, d)
                for delta in submasks(d):
                    total += 1
                    t = r | delta
                    found = t in answer
                    yes += found
                    assert self.greedy(r, d, t, False) == found
                    assert self.greedy(r, d, t, True) == found
                    if found:
                        for p in self.components(t)-self.components(r):
                            assert self.within[self.cones[p]] & t == p
        print(self.d, self.n, "moves", transitions,
              "restrictions", transitions*(1 << self.n),
              "matches", total, "extendible", yes)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    for arity in range(2, 6):
        e = Engine(arity, arity+4)
        print("cone recovery d", arity, "labelled presentations", len(e.models))
        if arity in (2, 3):
            Engine(arity, 5).check()
