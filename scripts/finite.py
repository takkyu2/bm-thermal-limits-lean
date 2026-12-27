"""Independent exact checks of the 32-state physical edge basis and boundary-field bond energies.
No random sampling. A probe records its integral Peierls exponent.
"""
from itertools import product

states = list(product((0, 1), repeat=5))


def charge(x):
    return x[0] + x[1]


def logical(x):
    signs = [2*s-1 for s in x[2:]]
    return ((x[1]-x[0])*signs[0]*signs[1]*signs[2], *signs)


def hop(x, c):
    if charge(x) != 1:
        return None
    y = list(x)
    y[0], y[1] = x[1], x[0]
    if c:
        y[c+1] ^= 1
    return tuple(y), 1-2*x[1]


if __name__ == "__main__":
    good = [x for x in states if charge(x) == 1]
    bad = [x for x in states if charge(x) != 1]
    assert len(set(map(logical, good))) == len(good) == 16
    assert len(bad) == 16
    for x in states:
        s = logical(x)
        assert 2*x[1] == charge(x) + s[0]*s[1]*s[2]*s[3]
        for c in range(4):
            if x in bad:
                assert hop(x, c) is None and s[0] == 0
                continue
            y, exponent = hop(x, c)
            assert hop(y, c) == (x, -exponent)
            assert exponent == y[1]-x[1]
            assert logical(y) == tuple((-v if i == c else v) for i, v in enumerate(s))
    print("M1 physical states", len(states), "good", len(good), "frozen", len(bad))
    print("M1 direction, inverse and logical flip checks", 4*len(good))
    # One bad edge freezes three end fields. Even opposite end fields
    # need not be equivalent to a free-end open chain of length two.
    costs = set()
    for x, y in product(bad, good):
        assert logical(x)[0]*logical(y)[0] == 0
        costs.add(-sum(a*b for a, b in zip(logical(x), logical(y))))
    assert costs == {-3, -1, 1, 3}
    print("M2 bad-good bond energies", *sorted(costs))
