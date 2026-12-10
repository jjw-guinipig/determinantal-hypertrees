"""Check the two-vertex saving using exact rank of the permitted boundary columns."""
from itertools import combinations, product
from math import gcd


def integral_rank(rows):
    pivots = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = v
                break
            w = pivots[j]
            a, b = w[j], v[j]
            v = [a*u-b*t for u,t in zip(v,w)]
            divisor = gcd(*v)
            if divisor > 1:
                v = [u//divisor for u in v]
    return len(pivots)


def check(n, q):
    edges = list(combinations(range(n), 2))
    triangles = [(edges.index((i,j)), edges.index((j,k)), edges.index((i,k)))
                 for i,j,k in combinations(range(n), 3)]
    tested = 0
    nonsingular = 0
    for f in product(range(q), repeat=len(edges)):
        S = [j for j,c in enumerate(f) if c]
        if not S:
            continue
        adjacency = [set() for _ in range(n)]
        for j in S:
            a,b = edges[j]
            adjacency[a].add(b)
            adjacency[b].add(a)
        components = []
        left = {i for i,neighbors in enumerate(adjacency) if neighbors}
        while left:
            pending = [next(iter(left))]
            vertices = set(pending)
            while pending:
                new = adjacency[pending.pop()]-vertices
                vertices.update(new)
                pending.extend(new)
            left -= vertices
            components.append((len(vertices), sum(len(adjacency[i]) for i in vertices)//2))
        columns = []
        for a,b,c in triangles:
            if (f[a]+f[b]-f[c]) % q:
                continue
            column = [int(j==a)+int(j==b)-int(j==c) for j in S]
            if any(column):
                columns.append(column)
        tested += 1
        if len(columns) >= len(S) and integral_rank(columns) == len(S):
            assert all(e >= v+2 for v,e in components), (n,q,f,components)
            nonsingular += 1
    return tested, nonsingular


def check_positive_example():
    # Cone off the upper circle of a mapping cylinder of degree 3.
    # Vertices 0..2 form the base circle, 3..11 the upper circle, 12 the apex.
    n = 13
    edges = list(combinations(range(n), 2))
    values = {}
    faces = []
    def oriented(a, b, g):
        key = tuple(sorted((a,b)))
        val = (g if a < b else -g) % 3
        assert key not in values or values[key] == val
        values[key] = val
    for i in range(9):
        a,b = i%3, (i+1)%3
        c,d = i+3, (i+1)%9+3
        g = int(a == 2)
        oriented(a,b,g)
        oriented(c,d,g)
        oriented(c,a,0)
        oriented(c,b,g)
        oriented(12,c,i//3)
        faces.extend(((c,d,b),(c,a,b),(12,c,d)))
    S = [e for e in edges if values.get(e,0)]
    cols = []
    for face in faces:
        a,b,c = sorted(face)
        row = [int(e==(a,b)) + int(e==(b,c)) - int(e==(a,c)) for e in S]
        assert sum(t * values[e] for t,e in zip(row,S)) % 3 == 0
        cols.append(row)
    rank = integral_rank(cols)
    assert rank == len(S)
    active = {i for e in S for i in e}
    assert len(active) + 2 <= len(S)
    return len(S),len(active),rank


if __name__ == '__main__':
    print("Degree-three Moore space (edges, vertices, rank):", check_positive_example())
    for n,q in ((4,3),(4,5),(5,3)):
        t,d = check(n,q)
        print(f'n={n}, q={q}: checked {t} nonzero cochains; {d} nonsingular.', flush=True)
