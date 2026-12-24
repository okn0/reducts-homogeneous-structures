"""Finite checks for the uniform-hypergraph manuscript. Standard library only.
Run from the project root with python -B Switches/check_switches.py.
No generated files and no input datasets.
"""
from collections import deque
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod


def multiply(p, q):
    return tuple(p[i] for i in q)


def closure(identity, generators, mul=multiply):
    found = {identity}
    todos = deque(found)
    steps = tuple(generators)
    while todos:
        p = todos.popleft()
        for q in steps:
            x = mul(p, q)
            if x not in found:
                found.add(x)
                todos.append(x)
    return frozenset(found)


@cache
def groups(b):
    e = tuple(range(b))
    perms = set(permutations(e))
    start = frozenset([e])
    found = {start}
    todo = [start]
    while todo:
        g = todo.pop()
        for a in perms - g:
            h = closure(e, g | {a})
            if h not in found:
                found.add(h)
                todo.append(h)
    assert len(found) == (0, 1, 2, 6, 30)[b]
    return tuple(sorted(found, key=lambda h: (len(h), sorted(h))))


@cache
def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


@cache
def comm(g, h):
    return frozenset(multiply(multiply(p, q), inverse(multiply(q, p)))
                     for p in g for q in h)


@cache
def powers(g, d):
    values = set()
    for p in g:
        q = tuple(range(len(p)))
        for _ in range(d):
            q = multiply(p, q)
        values.add(q)
    return frozenset(values)


@cache
def semiregular(g):
    return all(len({p[x] for p in g}) == len(g)
               for x in range(len(next(iter(g)))))


def systems(r, b):
    sub = groups(b)
    unit = sub[0]

    def visit(prefix):
        s = len(prefix)
        if s == r:
            yield prefix
            return
        for g in sub:
            row = prefix + (g,)
            if any(not powers(g, comb(r - t, s - t)) <= row[t]
                   for t in range(s)):
                continue
            if any(not comm(row[i], row[j]) <= g
                   for i in range(s + 1) for j in range(i + 1)
                   if i + j >= s):
                continue
            if any(not comm(g, row[j]) <= unit
                   for j in range(s + 1) if j + s >= r):
                continue
            yield from visit(row)
    yield from visit(())


@cache
def stirling(n, k):
    if n == 0 or k == 0:
        return int(n == k)
    return k * stirling(n - 1, k) + stirling(n - 1, k - 1)


def table():
    for r in range(1, 7):
        sep = {}
        for b in range(1, 5):
            total = bounded = 0
            for row in systems(r, b):
                total += 1
                bounded += all(semiregular(g) for g in row[1:])
            sep[b] = total, bounded
        full = {c: tuple(sum(stirling(c, b) * sep[b][f] for b in range(1, c + 1))
                         for f in (0, 1)) for c in range(1, 5)}
        assert full[2][0] == full[2][1]
        if r == 2:
            assert full[3] == (27, 21)
        print(f"r={r}  separated {sep}  with partitions {full}", flush=True)


def binary_basis(vectors):
    """Reduced echelon form over F_2, using integers as packed row vectors."""
    rows = {}
    for v in vectors:
        for j in sorted(rows, reverse=True):
            if v & (1 << j):
                v ^= rows[j]
        if v:
            j = v.bit_length() - 1
            for k in rows:
                if rows[k] & (1 << j):
                    rows[k] ^= v
            rows[j] = v
    return tuple(sorted(rows.values()))


def binary_test(r):
    n = 2 * r
    edges = tuple(sum(1 << v for v in e) for e in combinations(range(n), r))
    def incidences(k):
        for s in combinations(range(n), k):
            u = sum(1 << v for v in s)
            yield sum(1 << j for j, e in enumerate(edges) if e & u == u)
    cols = [binary_basis(incidences(k)) for k in range(r)]
    generated = {}
    for mask in product((0, 1), repeat=r):
        basis = binary_basis(v for i in range(r) if mask[i] for v in cols[i])
        generated[mask] = basis
    sat = {tuple(int(len(g) == 2) for g in row) for row in systems(r, 2)}
    assert len(set(generated.values())) == len(sat)
    assert {generated[m] for m in sat} == set(generated.values())
    for m in sat:
        assert len(generated[m]) == sum(ballot_count(n, j) for j in range(r) if m[j])
    print(f"binary n={n} masks={2**r} spans={len(sat)} including collapse={len(sat)+1}")


def ballot_count(n, j):
    return comb(n, j) - (comb(n, j-1) if j else 0)


def supports(n, r, ballot_only=False):
    for j in range(r):
        for u in combinations(range(n), j):
            if not ballot_only or all(x + 1 >= 2 * i for i, x in enumerate(u, 1)):
                yield frozenset(u)


def certified_size(n, row):
    return prod(len(g)**ballot_count(n, j) for j, g in enumerate(row))


def graph_test():
    """Direct group actions for every separated 3-colour graph system on four points."""
    e = tuple(range(3))
    n = 4
    edges = list(map(frozenset, combinations(range(n), 2)))
    def switches(u, g):
        return [tuple(p if u <= edge else e for edge in edges) for p in g]
    def array_mul(p, q):
        return tuple(multiply(x, y) for x, y in zip(p, q, strict=True))
    found = set()
    unit = (e,) * len(edges)
    for row in systems(2, 3):
        actual = closure(unit, (a for u in supports(n, 2)
                                for a in switches(u, row[len(u)])), array_mul)
        words = {unit}
        for u in supports(n, 2, True):
            words = {array_mul(x, y) for x in words for y in switches(u, row[len(u)])}
        assert words == actual and len(actual) == certified_size(n, row)
        found.add(actual)
    assert len(found) == 14
    print("graph n=4,b=3: 14 full group closures and ballot products agree")


def heisenberg_test(n):
    """Order by central elimination in UT(3,2)^E, independently of ballot coordinates.
    A triple x,y,z consists of packed bit vectors in the (12),(23),(13) slots.
    Products have third coordinate z+Z+xY. The central kernel of projection
    to the first two slots is generated by the reductions, squares and commutators.
    """
    edges = list(map(frozenset, combinations(range(n), 3)))
    size = len(edges)

    def mul(g, h):
        x, y, z = g
        u, v, w = h
        return x ^ u, y ^ v, z ^ w ^ (x & v)

    def order(ballot_only):
        lifts = {}
        central = []
        for u in supports(n, 3, ballot_only):
            mask = sum(1 << j for j, e in enumerate(edges) if u <= e)
            if len(u) == 2:
                central.append(mask)
                continue
            for lift in ((mask, 0, 0), (0, mask, 0)):
                while True:
                    x, y, z = lift
                    slot = (x | (y << size)).bit_length()
                    if not slot:
                        central.append(z)
                        break
                    if slot not in lifts:
                        lifts[slot] = lift
                        break
                    lift = mul(lift, lifts[slot])
        for x, y, _ in lifts.values():
            central.append(x & y)
        for (x, y, _), (u, v, _) in combinations(lifts.values(), 2):
            central.append((x & v) ^ (y & u))
        return 1 << (len(lifts) + len(binary_basis(central)))

    # UT(3,2) also acts faithfully on the four points of the affine plane.
    d8 = closure((0, 1, 2, 3), ((1, 2, 3, 0), (0, 3, 2, 1)))
    center = comm(d8, d8)
    row = (d8, d8, center)
    assert len(d8) == 8 and len(center) == 2
    assert row in set(systems(3, 4))
    actual = order(False)
    assert actual == order(True) == certified_size(n, row)
    print(f"triples n={n}, D8: order={actual}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    table()
    for arity in range(1, 7):
        binary_test(arity)
    graph_test()
    for points in (6, 7, 8, 9, 10, 12):
        heisenberg_test(points)
