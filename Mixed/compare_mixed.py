"""Independent two-colour count, plus tests of shared and commuting turns.

Do not generate restricted axis partitions, end matchings or record
permutations in formula_two. Use signed permutation groups and wreath products.
"""
from collections import Counter
from functools import cache
from math import comb
from count_mixed import (hist, total, signature, deck_group, discrete, certify,
                         commuting, systems)
from count import direct, wreath, signed, ident, raw_census
from compare_counts import lift_census

C2 = signed(1, ())


@cache
def signed_axes(*parts):
    return direct(tuple(wreath(C2, n) for n in parts if n))


@cache
def second_type(table):
    return signature(table, lift_census(table))


def formula_two(d):
    out = Counter()

    def add(n, h, r, pure, tab, multiplicity):
        out[n, h, r, pure, second_type(tab)] += multiplicity

    # s shared axes, a private to red, b private to blue. A red-only
    # slot and a blue-only slot can use the same raw axis, so choose
    # their positions independently in the complement of the shared axes.
    for s in range(d+1):
        for a in range(d-s+1):
            for b in range(d-s+1):
                raw = comb(d, s) * comb(d-s, a) * comb(d-s, b)
                n = s+a+b
                if n == 0:
                    add(0, 0, 0, 1, ((0,),), raw)
                    add(0, 0, 0, 2, C2, raw)
                    continue
                for r in range(s+1):
                    freq = raw * comb(s, r)
                    common = signed_axes(s-r, r)
                    if not a and not b:
                        # A single label, or two labels with f twisted circles.
                        add(n, n, r, 0, common, freq)
                        for f in range(r+1):
                            q = signed_axes(s-r, r-f, f)
                            if not f:
                                q = direct((q, C2))
                            add(n, n, r, 0, q, freq * comb(r, f))
                        continue
                    for i in range(a+1):
                        for j in range(b+1):
                            priv = signed_axes(a-i, i)
                            if (a, i) == (b, j):
                                block = wreath(priv, 2)
                            else:
                                block = direct((priv, signed_axes(b-j, j)))
                            tab = direct((common, block))
                            pure = int(s+a == 0) + int(s+b == 0)
                            add(n, n, r+i+j, pure, tab,
                                freq * comb(a, i) * comb(b, j))
                    # A common component made from two private axes needs
                    # all its other coordinates to agree. Two such pairs
                    # would require four distinct old colour boxes.
                    if a == b == 1:
                        add(n, s+1, r, 0, signed_axes(s+1-r, r), 4*freq)
                        add(n, s+1, r+1, 0, signed_axes(s-r, r+1), 2*freq)
    return out


def turns_test():
    # One turn shared by two palettes of size two. Both are flipped.
    local = (((0,), 2, ((0, (1, 0)),)), ((0, 1), 2, ((0, (1, 0)),)))
    turns = deck_group((True, False), local)
    assert len(turns) == 2 and (ident(2), (1, 0)) not in turns
    q = discrete((True, False), local, 0)
    assert len(q) == 8 and all(q[i][i] == 0 for i in range(8))
    assert len(raw_census(q)) == 16
    assert certify(q) == second_type(signed_axes(1, 1, 1))

    # Two circles on the same triple palette, both acting by one 3-cycle.
    # Allowed signs must agree, axis swap is free, and translation by
    # C3 is invisible in the quotient.
    pi = (1, 2, 0)
    data = (((0, 1), 3, ((0, pi), (1, pi))),)
    assert len(deck_group((True, True), data)) == 3
    q = discrete((True, True), data, 0)
    assert len(q) == 4 and len(raw_census(q)) == 5
    assert len(commuting(3, 2)) == 18
    assert ((1, 0, 2), (0, 2, 1)) not in commuting(3, 2)

    # If the same support uses two distinct commuting involutions on
    # four labels, the simultaneous turn subgroup has size four.
    p = (1, 0, 3, 2)
    r = (2, 3, 0, 1)
    other = (((0, 1), 4, ((0, p), (1, r))),)
    assert len(deck_group((True, True), other)) == 4
    assert certify(discrete((True, True), other, 0)) == second_type(signed_axes(2))

    # Exercise a nonrectangular raw domain. Swapping raw colours and
    # reordering the axes should not change the type-weight histogram.
    def partial(domains):
        h = Counter()
        for (n, cir, loc, u), weight in systems(3, domains).items():
            h[n, len(cir), sum(cir), u, certify(discrete(cir, loc, u))] += weight
        return h

    left = partial(((0, 1), (1, 2)))
    right = partial(((0, 2), (0, 1)))
    assert left == right
    print("three colours on overlapping pairs of axes", sum(left.values()),
          "systems and", total(left), "reducts")


def main():
    for d in range(3):
        a = formula_two(d)
        b = hist(2, d)
        assert a == b, (a-b, b-a)
        print("two colours, d =", d, "type bins", len(a),
              "systems", sum(a.values()), "reducts", total(a))
    turns_test()
    print("all checks passed")


if __name__ == "__main__":
    main()
