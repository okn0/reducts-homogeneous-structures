"""Count closed supergroups from the coloured order classification.

Finite, exact, standard library only. No isomorphism or conjugacy quotient
is taken on the subgroups. Original points and original colours are labelled.
"""
from __future__ import annotations

import argparse
import itertools as it
from collections import Counter, deque
from functools import cache
from math import comb, factorial, prod


def partitions(items):
    if not items:
        yield ()
        return
    a, *tail = items
    for p in partitions(tail):
        yield ((a,),) + p
        for i, b in enumerate(p):
            yield p[:i] + ((a,) + b,) + p[i + 1:]


@cache
def ordered_cell(m):
    # Designate the colours to become pure, split the others, merge labels.
    out = Counter()
    for n in range(m + 1):
        for split in partitions(tuple(range(n))):
            for labels in it.product(*(partitions(c) for c in split)):
                sizes = tuple(sorted(len(p) for p in labels))
                out[(sizes, m - n)] += comb(m, n)
    return out


def matchings(ends):
    if not ends:
        yield ()
        return
    x, *tail = ends
    yield from matchings(tail)
    for j, y in enumerate(tail):
        if x[1] == y[1]:
            for m in matchings(tail[:j] + tail[j + 1:]):
                yield ((x[0], y[0]),) + m


def ident(k):
    return tuple(range(k))


def compose(f, g):
    return tuple(f[x] for x in g)


def inverse(f):
    a = [None] * len(f)
    for x, z in enumerate(f):
        a[z] = x
    return tuple(a)


def cycle_type(p):
    left, sizes = set(range(len(p))), []
    while left:
        x = left.pop()
        y = p[x]
        k = 1
        while y != x:
            left.remove(y)
            y = p[y]
            k += 1
        sizes.append(k)
    return tuple(sorted(sizes))


@cache
def sew(sizes):
    """Return paths (k, ()), circles (k, cycle lengths), seam palettes."""
    ans = Counter()
    ends = tuple((j, k) for i, k in enumerate(sizes) for j in (2*i, 2*i + 1))
    for pairs in matchings(ends):
        palettes = tuple(sorted(sizes[x // 2] for x, _ in pairs))
        for colours in it.product(*(it.permutations(range(sizes[x // 2]))
                                    for x, _ in pairs)):
            edge = {}
            for (x, y), p in zip(pairs, colours):
                edge[x] = y, p
                edge[y] = x, inverse(p)
            comps = []
            unvisited = set(range(len(sizes)))
            for start in sorted(range(len(ends)), key=lambda j: j in edge):
                if start // 2 not in unvisited:
                    continue
                k = sizes[start // 2]
                x, travel = start, ident(k)
                while True:
                    unvisited.remove(x // 2)
                    y = x ^ 1
                    if y not in edge:
                        comps.append((k, ()))
                        break
                    x, p = edge[y]
                    travel = compose(p, travel)
                    if x == start:
                        comps.append((k, cycle_type(travel)))
                        break
            assert not unvisited
            ans[(tuple(sorted(comps)), palettes)] += 1
    return ans


def structures(orders, pure=0, points=0):
    choices = Counter({((), pure): 1})
    for m in orders:
        after = Counter()
        for (cs, p), a in choices.items():
            for (ds, q), b in ordered_cell(m).items():
                after[(tuple(sorted(cs+ds)), p+q)] += a*b
        choices = after
    ans = Counter()
    for (sizes, free), weight in choices.items():
        for part in partitions(tuple(range(free))):
            s = len(part)
            for (components, seams), ways in sew(sizes).items():
                assignments = Counter({points: 1})
                for k in seams:
                    out = Counter(assignments)
                    for t, v in assignments.items():
                        if t:
                            out[t-1] += t * k * v
                    assignments = out
                for t, v in assignments.items():
                    for r in range(t + 1):
                        # r labelled points remain. Others are absorbed into pure cells.
                        copies = comb(t, r) * s ** (t-r)
                        if copies:
                            ans[(components, s, r)] += weight * ways * v * copies
    return ans

def group(elements, multiply):
    elements = list(elements)
    index = {x: i for i, x in enumerate(elements)}
    assert len(elements) == len(index)
    table = tuple(tuple(index[multiply(x, y)] for y in elements) for x in elements)
    assert table[0] == ident(len(table)) and all(row[0] == i for i, row in enumerate(table))
    assert all(len(set(row)) == len(table) for row in table)
    return table


@cache
def signed(k, typ):
    pi = ()
    for a in typ:
        j = len(pi)
        pi += tuple(range(j + 1, j + a)) + (j,)
    if not typ:
        pi = ident(k)
    assert len(pi) == k
    powers = {ident(k)}
    p = pi
    while p not in powers:
        powers.add(p)
        p = compose(pi, p)

    def normal(s, p):
        return s, min(compose(t, p) for t in powers)

    def multiply(a, b):
        return normal(a[0] * b[0], compose(a[1], b[1]))

    reps = []
    for sign, target in [(1, pi), (-1, inverse(pi))]:
        for q in it.permutations(range(k)):
            if compose(q, pi) == compose(target, q) and normal(sign, q) == (sign, q):
                reps.append((sign, q))
    return group(reps, multiply)


@cache
def wreath(base, n):
    def multiply(x, y):
        p, a = x
        q, b = y
        return compose(p, q), tuple(base[a[q[i]]][b[i]] for i in range(n))
    return group(it.product(it.permutations(range(n)), it.product(range(len(base)), repeat=n)), multiply)


@cache
def direct(factors):
    factors = tuple(f for f in factors if len(f) > 1)
    if len(factors) == 1:
        return factors[0]
    return group(it.product(*(range(len(t)) for t in factors)),
                 lambda x, y: tuple(t[a][b] for t, a, b in zip(factors, x, y)))


def quotient(components, s, r):
    factors = [wreath(((0,),), n) for n in [s, r] if n > 1]
    for (k, typ), n in Counter(components).items():
        factors.append(wreath(signed(k, typ), n))
    return direct(tuple(factors))


def census(table):
    """BFS over generated subgroups via the right action on right cosets."""
    n = len(table)
    trivial = frozenset([0])
    found = {trivial}
    queue = deque([(trivial, ())])
    while queue:
        h, gens = queue.popleft()
        if len(h) == n:
            continue
        reps, cosets, where = [], [], [-1] * n
        for r in range(n):
            if where[r] < 0:
                block = [table[t][r] for t in h]
                for y in block:
                    where[y] = len(reps)
                reps.append(r)
                cosets.append(block)
        tried = {0}
        for i, x in enumerate(reps):
            if i in tried:
                continue
            # Replacing x by h1*x*h2 or its inverse generates the same extension.
            for t in h:
                tried.add(where[table[x][t]])
            ix = table[x].index(0)
            for t in h:
                tried.add(where[table[ix][t]])
            more = gens + (x,)
            orbit = [0]
            seen = {0}
            for j in orbit:
                step = table[reps[j]]
                for g in more:
                    z = where[step[g]]
                    if z not in seen:
                        seen.add(z)
                        orbit.append(z)
            sub = frozenset(it.chain.from_iterable(cosets[j] for j in orbit))
            assert len(sub) > len(h) and x in sub and n % len(sub) == 0
            if sub not in found:
                found.add(sub)
                queue.append((sub, more))
    return found


def raw_census(tab):
    """Independent direct closure without cosets or pruning."""
    n = len(tab)
    all_subs = [frozenset({0})]
    seen = set(all_subs)
    for h in all_subs:
        for x in range(1, n):
            if x in h:
                continue
            todo = list(h) + [x]
            reached = set(todo)
            for a in todo:
                for b in todo:
                    for c in (tab[a][b], tab[b][a]):
                        if c not in reached:
                            reached.add(c)
                            todo.append(c)
            sub = frozenset(todo)
            if sub not in seen:
                all_subs.append(sub)
                seen.add(sub)
    return seen


@cache
def subgroup_count(table):
    groups = census(table)
    if len(table) <= 48:
        assert groups == raw_census(table)
        for a in table:
            for b in table:
                for c in range(len(table)):
                    assert table[a[b[0]]][c] == a[b[c]]
    return len(groups)


def count(types, verbose=False):
    n, grouped = 0, Counter()
    for signature, mult in sorted(types.items()):
        table = quotient(*signature)
        sub = subgroup_count(table)
        n += mult * sub
        grouped[(len(table), sub)] += mult
        if verbose:
            print(signature, mult, len(table), sub, mult*sub)
    print("systems", sum(types.values()), "signatures", len(types), "groups", n,
          "by (order,subgroups)", dict(sorted(grouped.items())))
    return n


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--colours", type=int, choices=range(1, 5), default=3)
    cli.add_argument("--verbose", action="store_true")
    options = cli.parse_args()
    print("Q with a named point")
    assert count(structures((1, 1), points=1), options.verbose) == 116
    for m in range(1, options.colours + 1):
        print(f"{m} dense colours")
        n = count(structures((m,)), options.verbose)
        if m <= 2:
            assert n == (5, 69)[m-1]


if __name__ == "__main__":
    main()
