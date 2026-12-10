"""Exact finite regressions for the manuscript models. Run with Python 3.9+."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def column(t, edges, p, sign=1):
    a, b, c = t
    coefficients = {(a, b): sign, (b, c): sign, (a, c): -sign}
    return tuple(coefficients.get(e, 0) % p for e in edges)


def rank(columns, p):
    pivots = {}
    for col in columns:
        v = list(col)
        for i in range(len(v)):
            entry = v[i]
            if not entry:
                continue
            if i in pivots:
                v = [(x - entry * y) % p for x, y in zip(v, pivots[i])]
            else:
                pivots[i] = [(x * pow(entry, -1, p)) % p for x in v]
                break
    return len(pivots)


def pivot_and_orientation():
    vertices = range(7)
    edges = tuple(combinations(vertices, 2))
    # Four triangles, all sharing the same edge, all with private vertices.
    star = tuple((0, 1, j) for j in range(2, 6))
    for p, signs in product((3, 5, 7), product((-1, 1), repeat=4)):
        x, y = zip(*( (column(star[i], edges, p, signs[i]),
                        column(star[i+2], edges, p, signs[i+2])) for i in range(2) ))
        diff = [tuple((a-b) % p for a, b in zip(l, r)) for l, r in zip(x, y)]
        assert rank(x, p) == rank(diff, p) == 2
        assert rank([x[0], x[0]], p) == 1
        assert rank([diff[0], tuple(0 for _ in edges)], p) < 2
        assert rank([tuple(2*a % p for a in x[0])], p) == 1
        assert rank([], p) == 0
    # Exhaust all 4-face subsets on seven vertices; allow any pattern of shared vertices.
    count = 0
    for family in combinations(combinations(vertices, 3), 4):
        if not all(set(t).difference(*(set(s) for s in family if s != t)) for t in family):
            continue
        count += 1
        for p in (3, 5):
            cols = [column(t, edges, p) for t in family]
            assert rank(cols, p) == 4
            for pairing in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)):
                i, j, k, l = pairing
                diff = [tuple((a-b) % p for a, b in zip(cols[h], cols[r]))
                        for h, r in ((i, j), (k, l))]
                assert rank(diff, p) == 2
    return count


def weighted_tuples(remaining, weights, draws):
    if not draws:
        return {(): Q(1)}
    assert draws <= len(remaining)
    total = sum(weights.get(t, 0) for t in remaining)
    law = {}
    for t in remaining:
        mass = Q(weights.get(t, 0), total) if total else Q(1, len(remaining))
        if mass:
            for tail, prob in weighted_tuples(remaining - {t}, weights, draws - 1).items():
                law[(t,) + tail] = mass * prob
    return law


def weighted_and_containment():
    faces = tuple(combinations(range(5), 3))
    population = frozenset(faces[:-1])  # One existing tree face excluded.
    w = {faces[0]: 3, faces[1]: 1, faces[-1]: 10}
    law = weighted_tuples(population, w, 3)
    assert sum(law.values()) == 1
    assert all(len(set(x)) == len(x) and set(x) <= population for x in law)
    assert all(pr == Q(3 if x[0] == faces[0] else 1, 4*(len(population)-2))
               for x, pr in law.items())
    uniform = weighted_tuples(population, {}, 2)
    assert set(uniform.values()) == {Q(1, len(population)*(len(population)-1))}
    assert weighted_tuples(population, {}, 0) == {(): Q(1)}
    proposal = {t: Q(i, sum(range(1, len(faces)+1))) for i, t in enumerate(faces, 1)}
    for size in range(6):
        for U in combinations(range(5), size):
            mass = sum(prob for t, prob in proposal.items() if set(t) <= set(U))
            assert mass <= comb(size, 3) * max(proposal.values())
    # Rank zero mod p does not make multiplication by p the zero map on Z/p².
    # The unconditional p^{-rank} formula is specific to the residue field.
    for p in (3, 5):
        assert len({(p*x) % (p*p) for x in range(p*p)}) == p
        for u in range(5):
            for r in range(u+1):
                assert Q(1, p**r) - Q(1, p**u) >= Q(p-1, p**u) * (r < u)
    # For two proposals the failure event is equality of faces.
    collision = sum(q*q for q in proposal.values())
    assert collision == sum(q*r for x,q in proposal.items() for y,r in proposal.items() if x == y)
    assert collision <= max(proposal.values())
    base = Q(1, len(faces))
    assert sum((q-base)**2 for q in proposal.values()) == collision-base


def symmetric_charge():
    vertices = range(4)
    edges = tuple(combinations(vertices, 2))
    count = 0
    for mask in range(2**len(edges)):
        neighbors = {i: set() for i in vertices}
        for b, (i,j) in enumerate(edges):
            if mask >> b & 1:
                neighbors[i].add(j)
                neighbors[j].add(i)
        def charge(i, j):
            common = neighbors[i] & neighbors[j]
            if i == j or not neighbors[i]:
                return Q(0)
            return Q(2*len(common), len(neighbors[i])) + sum(
                Q(1, max(len(neighbors[j]), len(neighbors[w]))) for w in common)
        for i,j in edges:
            if j in neighbors[i]:
                continue
            di, dj = len(neighbors[i])+1, len(neighbors[j])+1
            actual = sum(Q(1, di+dj) + Q(1, di+len(neighbors[w])) + Q(1, dj+len(neighbors[w]))
                         for w in neighbors[i] & neighbors[j])
            assert actual <= min(charge(i,j), charge(j,i))
            count += 1
        assert 2*sum(min(charge(i,j), charge(j,i)) for i,j in edges) <= sum(
            charge(i,j) for i in vertices for j in vertices)
    return count


if __name__ == "__main__":
    n = pivot_and_orientation()
    weighted_and_containment()
    k = symmetric_charge()
    print(f"PASS: {n} private-vertex families, 48 signed shared-edge cases, "
          f"weighted and collision identities, {k} forest exposures.")
