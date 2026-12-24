"""Two independent checks on count.py.

Systems: exponential generating series rather than end matchings.
Subgroups: build a cyclic series, then extend subgroups up each quotient.
Covers all the finite groups used for the table up to four colours.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import cache
from math import factorial, prod

import count


@cache
def stirling(n, i):
    if i == 0 or n == 0:
        return int(n == i)
    return i * stirling(n - 1, i) + stirling(n - 1, i - 1)


def parts(n, low=1):
    if n == 0:
        yield ()
    for a in range(low, n + 1):
        for b in parts(n - a, a):
            yield (a,) + b


def class_den(typ):
    return prod(t ** a * factorial(a) for t, a in Counter(typ).items())


def structures_series(m):
    # EGF in x=exp(z)-1. A single dense colour block of identified
    # original colours has generating series x.
    coeffs = {}
    for k in range(1, m + 1):
        coeffs[k, ()] = {r*k: Fraction(2**(r-1), factorial(k)) for r in range(1, m//k + 1)}
        for typ in parts(k):
            coeffs[k, typ] = {r*k: Fraction(2**(r-1), r*class_den(typ))
                              for r in range(1, m//k + 1)}

    def product(a, b):
        z = Counter()
        for i, u in a.items():
            for j, v in b.items():
                if i+j <= m:
                    z[i+j] += u*v
        return z

    def walk(components, data, low, left):
        div = prod(factorial(c) for c in Counter(components).values())
        for s in range(left + 1):
            v = sum(a*factorial(i+s)*stirling(m, i+s) for i, a in data.items()) / (factorial(s)*div)
            assert isinstance(v, Fraction) and v.denominator == 1
            if v:
                ans[components, s, 0] = int(v)
        for k, typ in coeffs:
            if low <= (k, typ) and k <= left:
                walk(components + ((k, typ),), product(data, coeffs[k, typ]), (k, typ), left-k)

    ans = Counter()
    walk((), {0: Fraction(1)}, (0, ()), m)
    return ans


def cyclic_series(table):
    universe = frozenset(range(len(table)))
    inv = [t.index(0) for t in table]

    def prime_order(x):
        n, y = 1, x
        while y != 0:
            y = table[y][x]
            n += 1
        return n if n > 1 and all(n % k for k in range(2, n)) else None

    def descend(h):
        if len(h) == 1:
            return []
        # Find a proper nontrivial normal subgroup by closing a prime-order
        # element under conjugation and multiplication. If none, h is cyclic prime.
        for x in sorted(h):
            p = prime_order(x)
            if not p:
                continue
            if p == len(h):
                return [(h, x, p)]
            conj = {table[table[t][x]][inv[t]] for t in h}
            orbit, seen = [0], {0}
            for a in orbit:
                for b in conj:
                    c = table[a][b]
                    if c not in seen:
                        seen.add(c)
                        orbit.append(c)
            if len(seen) < len(h):
                u = frozenset(seen)
                # Insert a sequence u <= ... <= h from a smaller quotient.
                rep = [0]
                index = {t: 0 for t in u}
                for t in sorted(h-u):
                    if t not in index:
                        index.update({table[t][y]: len(rep) for y in u})
                        rep.append(t)
                q = tuple(tuple(index[table[a][b]] for b in rep) for a in rep)
                steps = descend(u)
                for l, y, p in cyclic_series(q):
                    steps.append((frozenset(t for t in h if index[t] in l), rep[y], p))
                return steps
        raise ValueError("No prime cyclic series; outside the tested range.")

    return descend(universe)


def lift_census(table):
    # For H normal of prime index p in L and chosen x outside H,
    # V not contained in H has U=V intersect H, plus exactly one coset
    # yU in xH: y normalises U and y^p lies in U.
    inv = [t.index(0) for t in table]
    conjugate = tuple(tuple(table[table[y][u]][inv[y]] for u in range(len(table)))
                      for y in range(len(table)))
    h = frozenset([0])
    groups = {h}
    for l, x, p in cyclic_series(table):
        assert len(l) == p*len(h) and h < l and x in l-h
        assert all(conjugate[t][a] in h for t in l for a in h)
        ys = frozenset(table[x][t] for t in h)
        before = set(groups)
        for u in before:
            candidates = set(ys)
            while candidates:
                y = candidates.pop()
                candidates.difference_update(table[y][v] for v in u)
                if not all(conjugate[y][v] in u for v in u):
                    continue
                powers = [0]
                for _ in range(p):
                    powers.append(table[y][powers[-1]])
                if powers[-1] not in u:
                    continue
                v = frozenset(table[z][a] for z in powers[:-1] for a in u)
                assert v & h == u and len(v) == p*len(u) and v not in groups
                groups.add(v)
        h = l
    assert len(h) == len(table)
    return groups

def main():
    checked = {}
    for m, target in enumerate([5, 69, 1399, 42587], 1):
        types = structures_series(m)
        assert types == count.structures((m,))
        total = 0
        for rec, mult in types.items():
            table = count.quotient(*rec)
            if table not in checked:
                first = count.census(table)
                second = lift_census(table)
                assert first == second
                checked[table] = len(second)
            total += mult * checked[table]
        assert total == target
        print(m, "colours:", sum(types.values()), "systems", total, "reducts")
    print("compared every subgroup of", len(checked), "tables up to order", max(map(len, checked)))


if __name__ == "__main__":
    main()
