"""Exact finite regressions for the determinantal hypertree model. Python standard library only."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb

from check_bicyclic import integral_rank
from check_revision import rank, weighted_tuples


def determinant(rows):
    """Fraction-free elimination with row swaps."""
    mat = [list(row) for row in rows]
    sign = previous = 1
    for i in range(len(mat) - 1):
        pivot = next((j for j in range(i, len(mat)) if mat[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            mat[i], mat[pivot] = mat[pivot], mat[i]
            sign = -sign
        value = mat[i][i]
        for j in range(i + 1, len(mat)):
            for k in range(i + 1, len(mat)):
                a = mat[j][k] * value - mat[j][i] * mat[i][k]
                assert a % previous == 0
                mat[j][k] = a // previous
            mat[j][i] = 0
        previous = value
    return sign * mat[-1][-1] if mat else 1


def boundary(t, edges):
    a, b, c = sorted(t)
    return [int(e == (a, b)) + int(e == (b, c)) - int(e == (a, c)) for e in edges]


def check_determinantal_law(n):
    edges = list(combinations(range(1, n), 2))
    faces = tuple(combinations(range(n), 3))
    cols = [boundary(t, edges) for t in faces]
    total = 0
    incidence = dict.fromkeys(faces, 0)
    for basis in combinations(range(len(faces)), len(edges)):
        w = determinant(cols[j] for j in basis) ** 2
        total += w
        for j in basis:
            incidence[faces[j]] += w
    assert total == n ** comb(n-2, 2)
    assert all(Fraction(w, total) == Fraction(3, n) for w in incidence.values())
    return total


def restriction():
    count = 0
    U = set(range(4))
    for vector in product((0, 1, 3), repeat=4):
        w = dict(enumerate(vector))
        proposal = weighted_tuples(U, w, 1)
        for m in range(5):
            for subset in combinations(U, m):
                S = set(subset)
                for u in range(m + 1):
                    base = weighted_tuples(U, w, u)
                    restricted = weighted_tuples(S, w, u)
                    bad = sum(v for k, v in base.items() if not set(k) <= S)
                    tv = sum(abs(base.get(k, 0) - restricted.get(k, 0))
                             for k in base.keys() | restricted.keys()) / 2
                    assert tv == bad
                    for x in permutations(S, u):
                        q = Fraction(1)
                        for a in x:
                            q *= proposal.get((a,), 0)
                        assert restricted.get(x, 0) >= max(base.get(x, 0), q)
                    count += 1
    return count


def check_odd_torsion():
    # Build an actual tree from a degree-three mapping cylinder. Use an extra
    # anchor vertex and all anchor faces over edges outside the support.
    values, faces = {}, []
    def put(a, b, value):
        t = tuple(sorted((a, b)))
        value = (value if a < b else -value) % 3
        assert t not in values or values[t] == value
        values[t] = value
    for i in range(9):
        a, b = i % 3, (i + 1) % 3
        c, d = i + 3, (i + 1) % 9 + 3
        g = int(a == 2)
        for entry in [(a,b,g),(c,d,g),(c,a,0),(c,b,g),(12,c,i//3)]:
            put(*entry)
        faces.extend([(c,d,b),(c,a,b),(12,c,d)])
    support = [e for e in sorted(values) if values[e]]
    columns, selected = [], []
    for t in faces:
        row = boundary(t, support)
        if integral_rank(columns + [row]) > len(columns):
            columns.append(row)
            selected.append(tuple(sorted(t)))
    assert abs(determinant(columns)) == 3
    all_edges = list(combinations(range(13), 2))
    full_faces = selected + [(*e, 13) for e in all_edges if e not in support]
    assert len(full_faces) == len(set(full_faces)) == len(all_edges)
    assert abs(determinant(boundary(t, all_edges) for t in full_faces)) == 3
    assert rank(columns, 3) == len(support)-1
    generator = tuple(values[e] for e in support)
    assert all(sum(a*b for a,b in zip(row, generator)) % 3 == 0 for row in columns)
    surjections = [tuple(k*g % 3 for g in generator) for k in (1,2)]
    # In this tree H_1 is cyclic of order 3. Check simultaneous killing,
    # including repeated and negated cycles, against the augmented rank.
    sample = list(combinations(range(14), 3))[::11]
    tested = 0
    for s, t in product(sample, repeat=2):
        a, b = boundary(s, support), boundary(t, support)
        for z in ([a,b], [[x-y for x,y in zip(a,b)]]):
            killed = sum(all(sum(i*j for i,j in zip(c,f)) % 3 == 0 for c in z)
                         for f in surjections)
            assert killed == 3 ** (len(support) - rank(columns + z, 3)) - 1
            # Count evaluations by zero, one, two in the cyclotomic ring
            # Z[X]/(X²+X+1). Summing characters leaves exactly 3^k per zero.
            coeff = [0,0,0]
            for f in surjections:
                y = [sum(i*j for i,j in zip(c,f)) % 3 for c in z]
                for chi in product(range(3), repeat=len(z)):
                    coeff[sum(i*j for i,j in zip(y,chi)) % 3] += 1
            assert coeff[1] == coeff[2] and coeff[0]-coeff[2] == killed * 3**len(z)
            tested += 1
    return len(full_faces), tested


if __name__ == "__main__":
    for n in (4,5):
        print(f"N={n}: total squared determinant weight {check_determinantal_law(n)}, all face probabilities 3/N")
    print("Weighted restriction, fallback and IID domination cases:", restriction())
    print("Explicit order-three hypertree (faces, integral-cycle test families):", check_odd_torsion())
