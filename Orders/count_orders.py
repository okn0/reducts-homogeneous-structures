"""Finite quotient count for the generic d orders. Shares the verified
finite-group calculations with the coloured-chain paper."""
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "Colours"))
from count import direct, wreath, signed, census
from compare_counts import lift_census


def arity(d):
    n = 4
    while factorial(n-1) < 2*d:
        n += 1
    return n


def main():
    block = signed(1, ())
    exact = []
    for s in range(5):
        sizes = []
        for t in range(s+1):
            tab = direct((wreath(block, t), wreath(block, s-t)))
            assert len(tab) == 2**s*factorial(t)*factorial(s-t)
            sub = census(tab)
            assert sub == lift_census(tab)
            sizes.append(len(sub))
        full = sum(comb(s,t)*a for t,a in enumerate(sizes))
        exact.append(full)
        total = sum(comb(s,i)*n for i,n in enumerate(exact))
        print(s, sizes, "all active", full, "total", total, "arity", arity(s))
        if s <= 3:
            assert total == (1,5,39,509)[s]


if __name__ == "__main__":
    main()
