"""Exhaustive finite tests for Sections 5--7, independent orders.
Uses only the standard library. Run with assertions enabled.
"""
from collections import deque
from functools import cache
from itertools import permutations, product
from math import factorial


@cache
def arrangements(n):
    return tuple(permutations(range(n)))


def signed_actions(d):
    for perm in arrangements(d):
        for signs in product((1, -1), repeat=d):
            yield tuple(zip(perm, signs, strict=True))


def action_order(h):
    """Apply the signed permutation to distinct positive names."""
    initial = tuple(range(1, len(h)+1))
    state = initial
    for m in range(1, 2*factorial(len(h))+1):
        state = tuple(state[i]*s for i, s in h)
        if state == initial:
            return m
    raise AssertionError(h)


def split_choices(h):
    choices = [(1, -1, 0) if i != 0 and h[i] == (i, 1) else (1, -1)
               for i in range(len(h))]
    return product(*choices)


def step(state, before, h, split):
    """Left unchanged. On right, output axis j reads h[j].
    Zero split means that the original entire order still applies.
    """
    after = tuple(tuple(x for x in row if x not in before) for row in state)
    out = []
    for j, (i, s) in enumerate(h):
        if split[j]:
            a = tuple(x for x in state[j] if x in before)
            b = after[i][::s]
            out.append(a+b if split[j] > 0 else b+a)
        else:
            assert h[j] == (j, 1)
            out.append(state[j])
    return tuple(out)


def repeat_test(d, n):
    """The k-order is fixed to the identity by relabelling. Test every other order."""
    first = tuple(range(n))
    patterns = trials = 0
    for h in signed_actions(d):
        for split in split_choices(h):
            if not any(split[1:]):
                continue
            patterns += 1
            rounds = 2 * action_order(h)
            for rest in product(arrangements(n), repeat=d-1):
                initial = (first, *rest)
                for cut in range(n+1):
                    trials += 1
                    side = frozenset(range(cut))
                    current = initial
                    for _ in range(rounds):
                        assert frozenset(current[0][:len(side)]) == side
                        current = step(current, side, h, split)
                        if split[0] < 0:
                            side = frozenset(first)-side
                    assert current[0] == first
                    for j in range(1, d):
                        # If the primary parts swap each round, the last step
                        # starts with the sides reversed.
                        flag = split[j]*split[0]
                        key = lambda x, flag=flag: flag * int(x >= cut)
                        expect = tuple(sorted(initial[j], key=key))
                        # No separation at the last step is possible only for a
                        # fixed positive axis that was never separated.
                        assert current[j] == expect, (initial, cut, h, split, current)
    print(f"axis return d={d} n={n}: patterns={patterns}, trials={trials}")


def closure_size(n, generators):
    unit = tuple(range(n))
    group = {unit}
    q = deque([unit])
    while q:
        row = q.popleft()
        for p in generators:
            current = tuple(row[i] for i in p)
            if current not in group:
                group.add(current)
                q.append(current)
    return len(group)


def order_test(n):
    unit = tuple(range(n))
    for swap in (False, True):
        def suffix(k):
            start = unit[:k]
            tail = unit[k:][::-1]
            return tail+start if swap else start+tail
        assert closure_size(n, {suffix(k) for k in range(n+1)}) == factorial(n)
    cyclic = {(0, 1, 2), (1, 2, 0), (2, 0, 1)}
    for p in arrangements(3):
        gens = set()
        for i in range(n+1):
            for j in range(i, n+1):
                parts = unit[:i], unit[i:j], unit[j:]
                gens.add(sum((parts[t] for t in p), ()))
        size = closure_size(n, gens)
        expect = 1 if p == (0, 1, 2) else n if p in cyclic else factorial(n)
        assert size == expect, (n, p, size)
    print(f"positional groups n={n}: two suffix tests and six block orders passed")


def boundary_test(m):
    """All rotations and all choices of an incident block end."""
    for rotation in range(m):
        blocks = tuple(range(rotation, m)) + tuple(range(rotation))
        for s in range(1, m):
            good = []
            for j in range(m+1):
                sources = []
                if j > 0:
                    sources.append(blocks[j-1] + 1)
                if j < m:
                    sources.append(blocks[j])
                if all(i == s for i in sources):
                    good.append(j)
            # An input cut sent to the seam can use either outside boundary.
            expected = [0, m] if rotation == s else [(s-rotation) % m]
            assert good == expected, (m, rotation, s, good, expected)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    for length in range(2, 9):
        order_test(length)
    for gaps in range(2, 31):
        boundary_test(gaps)
    print("all boundary choices for 2 to 30 gaps passed")
    repeat_test(2, 6)
    repeat_test(3, 3)
