"""Exact finite computations for the classification in Paper/mixed.tex.

The inputs specify the original labelled colours on each original axis.
The search retains all choices of labelled subgroups. No packages are needed.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import factorial, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Colours"))
from count import compose, inverse, ident, partitions, group, direct, wreath, census
from compare_counts import lift_census


def blocks(domain):
    """Positions retained on one axis, partitioned into independent axes."""
    for n in range(len(domain) + 1):
        for live in combinations(domain, n):
            yield from partitions(live)


def reduce_presentations(m, domains):
    counts = Counter()
    for separated in product(*(blocks(d) for d in domains)):
        axes = sum(separated, ())
        classes = defaultdict(list)
        for x in range(m):
            classes[tuple(i for i, a in enumerate(axes) if x in a)].append(x)
        choices = sorted(classes)
        for grouped in product(*(partitions(classes[a]) for a in choices)):
            sizes = {a: len(g) for a, g in zip(choices, grouped)}
            pure = sizes.pop((), 0)
            counts[(len(axes), tuple(sorted(sizes.items())), pure)] += 1
    return counts


def partial_matchings(ends):
    if not ends:
        yield ()
        return
    x, *tail = ends
    yield from partial_matchings(tail)
    for i, y in enumerate(tail):
        for part in partial_matchings(tail[:i] + tail[i + 1:]):
            yield ((x, y),) + part


def components(n, matching):
    graph = [set() for _ in range(n)]
    unused = set(range(2*n))
    for x, y in matching:
        unused.remove(x)
        unused.remove(y)
        graph[x // 2].add(y // 2)
        graph[y // 2].add(x // 2)
    unseen = set(range(n))
    parts, circles = [], []
    while unseen:
        todo = [min(unseen)]
        for x in todo:
            unseen.remove(x)
            todo += sorted(graph[x] - set(todo))
        parts.append(tuple(sorted(todo)))
        circles.append(not any(e//2 in todo for e in unused))
    return tuple(parts), tuple(circles)


def palette_choices(parts, sizes):
    comp = {i: p for p, part in enumerate(parts) for i in part}
    images = {}
    for axes, k in sizes:
        label = tuple(sorted(comp[i] for i in axes))
        if len(label) != len(set(label)):
            return
        if label in images and images[label] != k:
            return
        images[label] = k
    boxes = 0
    ways = 1
    for label, k in images.items():
        n = prod(len(parts[p]) for p in label)
        boxes += n
        ways *= factorial(k)**(n-1)
    # Exact supports are unique. Equality proves there is a palette in
    # every required chart, even when two axes have been joined.
    if boxes == len(sizes):
        yield tuple(sorted(images.items())), ways


@cache
def commuting(k, n):
    if n == 0:
        return ((),)
    return tuple(previous + (g,) for previous in commuting(k, n-1)
                 for g in permutations(range(k))
                 if all(compose(g, h) == compose(h, g) for h in previous))


def systems(m, domains):
    output = Counter()
    for (n, sizes, pure), weight in reduce_presentations(m, domains).items():
        for matching in partial_matchings(tuple(range(2*n))):
            parts, circles = components(n, matching)
            for palettes, ways in palette_choices(parts, sizes):
                turnaxes = [tuple(p for p in s if circles[p]) for s, k in palettes]
                choices = [commuting(k, len(ps)) for ps, (_, k) in zip(turnaxes, palettes)]
                for turns in product(*choices):
                    local = tuple((s, k, tuple(zip(ps, t))) for (s, k), ps, t
                                  in zip(palettes, turnaxes, turns))
                    output[(n, circles, local, pure)] += weight * ways
    return output


def compose_lists(f, g):
    return tuple(compose(u, v) for u, v in zip(f, g, strict=True))


def deck_group(circles, local):
    """One generator per circle, acting on all its supports at once."""
    unit = tuple(ident(k) for s, k, turns in local)
    gens = [tuple(dict(turns).get(p, ident(k)) for s, k, turns in local)
            for p in range(len(circles)) if circles[p]]
    queue = [unit]
    seen = {unit}
    for f in queue:
        for x in gens:
            h = compose_lists(x, f)
            if h not in seen:
                seen.add(h)
                queue.append(h)
    return tuple(queue)


@cache
def discrete(circles, local, pure):
    deck = deck_group(circles, local)
    n = len(circles)
    ids = {s: i for i, (s, k, t) in enumerate(local)}
    turns = [dict(t) for s, k, t in local]
    sizes = [k for s, k, t in local]
    targets = {}
    reps = []

    @cache
    def normalize(tau, bij):
        indices = targets[tau]
        return min(compose_lists(tuple(d[j] for j in indices), bij) for d in deck)

    total = 0
    for tau in permutations(range(n)):
        if any(circles[i] != circles[j] for i, j in enumerate(tau)):
            continue
        images = [tuple(sorted(tau[p] for p in s)) for s in ids]
        if any(y not in ids or sizes[ids[y]] != sizes[i] for i, y in enumerate(images)):
            continue
        targets[tau] = tuple(ids[y] for y in images)
        for eps in product((1, -1), repeat=n):
            def good(i, f):
                other = turns[targets[tau][i]]
                for p, g in turns[i].items():
                    h = other[tau[p]]
                    if eps[p] < 0:
                        h = inverse(h)
                    if compose(f, g) != compose(h, f):
                        return False
                return True

            for bij in product(*(tuple(f for f in permutations(range(k)) if good(i, f))
                                 for i, k in enumerate(sizes))):
                total += 1
                if bij == normalize(tau, bij):
                    reps.append((tau, eps, bij))
    assert total == len(deck) * len(reps)

    def mul(a, b):
        p, u, f = a
        q, v, g = b
        r = compose(p, q)
        signs = tuple(u[q[i]] * v[i] for i in range(n))
        code = compose_lists(tuple(f[j] for j in targets[q]), g)
        return r, signs, normalize(r, code)

    table = group(reps, mul)
    return direct((table, wreath(((0,),), pure)))


def signature(tab, subgroups):
    return len(tab), tuple(sorted(Counter(len(h) for h in subgroups).items()))


@cache
def certify(tab):
    a = census(tab)
    b = lift_census(tab)
    assert a == b
    # Associativity on the complete multiplication tables used here.
    for x in tab:
        for y, xy in enumerate(x):
            assert tab[xy] == tuple(x[z] for z in tab[y])
    return signature(tab, a)


def category(n, circles, pure, table_type):
    return n, len(circles), sum(circles), pure, table_type


def hist(m, d):
    data = systems(m, (tuple(range(m)),)*d)
    h = Counter()
    for (n, cir, loc, pure), weight in data.items():
        sig = certify(discrete(cir, loc, pure))
        h[category(n, cir, pure, sig)] += weight
    return h


def total(histogram):
    return sum(weight * sum(z for _, z in key[-1][1]) for key, weight in histogram.items())


def main():
    for m, d, known in ((1, 1, 5), (1, 2, 39), (1, 3, 509),
                        (2, 1, 69), (3, 1, 1399), (2, 2, None)):
        result = hist(m, d)
        number = total(result)
        print("colours", m, "orders", d, "systems", sum(result.values()),
              "reducts", number, "largest group", max(k[-1][0] for k in result))
        if known is not None:
            assert number == known
        if m == d == 2:
            for i in range(5):
                part = {k: v for k, v in result.items() if k[0] == i}
                print("  restricted axes", i, "systems", sum(part.values()),
                      "reducts", total(part))
    print("distinct multiplication tables checked", certify.cache_info().currsize)


if __name__ == "__main__":
    main()
