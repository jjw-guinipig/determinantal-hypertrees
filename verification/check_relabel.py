"""Exact finite checks for vertex relabeling, scalar defects, and collision moments."""

from fractions import Fraction
from itertools import combinations, permutations, product

from check_manuscript import boundary, determinant
from check_revision import rank


def sign(triple):
    return (-1) ** sum(a > b for a, b in combinations(triple, 2))


def map_triangle(face, perm):
    ordered = tuple(perm[i] for i in face)
    return tuple(sorted(ordered)), sign(ordered)


def minor_invariance(n):
    """Recompute every sign, including changes of anchor and reordered columns."""
    edges = tuple(combinations(range(1, n), 2))
    faces = tuple(combinations(range(n), 3))
    cols = {t: boundary(t, edges) for t in faces}
    minors = {sample: determinant(cols[t] for t in sample)
              for sample in combinations(faces, len(edges))}
    counts = 0
    for perm in permutations(range(n)):
        mapping = {t: map_triangle(t, perm) for t in faces}
        anchor = [mapping[(0, i, j)] for i, j in edges]
        action = [[orientation*cols[t][e] for e in range(len(edges))]
                  for t, orientation in anchor]
        det_action = determinant(action)
        assert abs(det_action) == 1
        for t, (target, orientation) in mapping.items():
            new = [sum(coeff * action[i][e] for i, coeff in enumerate(cols[t]))
                   for e in range(len(edges))]
            assert new == [orientation*v for v in cols[target]]
        for sample, value in minors.items():
            image = [mapping[t][0] for t in sample]
            signed_det = det_action * value
            for t in sample:
                signed_det *= mapping[t][1]
            assert minors[tuple(sorted(image))] * sign(image) == signed_det
            counts += 1
    return counts


def add_face(coords, face):
    a, b, c = face
    return coords(a, b) + coords(b, c) + coords(c, a)


def orbit_moments():
    """Use a representative of the nonzero F3 class of the degree-three tree
    from check_manuscript. Compare arbitrary placements with placements after
    relabeling the tree and with a directly reanchored cochain representative."""
    values = {}
    def put(a, b, v):
        key = tuple(sorted((a, b)))
        val = (v if a < b else -v) % 3
        assert key not in values or values[key] == val
        values[key] = val
    for i in range(9):
        a, b, c, d = i % 3, (i + 1) % 3, i + 3, (i + 1) % 9 + 3
        v = int(a == 2)
        for edge in [(a,b,v),(c,d,v),(c,a,0),(c,b,v),(12,c,i//3)]:
            put(*edge)
    def f(a,b):
        return values.get(tuple(sorted((a,b))), 0) * (1 if a < b else -1)
    support = range(14)
    perm = tuple((5*i+3) % 14 for i in support)
    inv = {v:i for i,v in enumerate(perm)}
    def relabeled(a,b):
        return f(inv[a],inv[b])
    def gauge(a,b):
        return (relabeled(a,b) - relabeled(0,b) + relabeled(0,a)) % 3
    counts, direct = [0]*9, [0]*9
    for x in permutations(support,4):
        y = tuple(perm[i] for i in x)
        def evaluate(x, cochain):
            first = add_face(cochain, (x[1],x[3],x[0]))
            second = add_face(cochain, (x[0],x[2],x[3])) - first
            return (first % 3, second % 3)
        a,b = evaluate(x,f)
        assert evaluate(y,gauge) == (a,b)
        counts[3*a+b] += 1
        i,j = evaluate(x,gauge)
        direct[3*i+j] += 1
    assert counts == direct and all(counts)
    return sum(counts)


def scalar_moments():
    """Enumerate all residue cochains in star coordinates and every signed
    pair of boundaries or ordered differences. Empty, repeated, and dependent
    families are included. Check the exact annihilator probability."""
    total = 0
    edges = tuple(combinations(range(1, 4), 2))
    faces = tuple(combinations(range(4), 3))
    signed = {tuple(s*a for a in boundary(t,edges)) for t in faces for s in (-1,1)}
    differences = {tuple(a-b for a,b in zip(x,y)) for x,y in product(signed,repeat=2)}
    for p in (3,5):
        labels = list(product(range(p),repeat=len(edges)))
        rows = signed | differences
        zero_tests = {v:{i for i,cochain in enumerate(labels)
                         if sum(a*b for a,b in zip(v,cochain)) % p == 0} for v in rows}
        for mat in [()] + [(v,) for v in rows] + list(product(rows,repeat=2)):
            r = rank(mat,p) if mat else 0
            good = set(range(len(labels)))
            for v in mat:
                good &= zero_tests[v]
            killed = Fraction(len(good),len(labels))
            assert killed == Fraction(1,p**r)
            if r < len(mat):
                assert killed - Fraction(1,p**len(mat)) >= Fraction(p-1,p**len(mat))
            total += 1
    return total


def conditional_collision():
    """Compare collision excess to its conditional TV and to direct counting
    for the six distinct surjections of the cyclic group of order 9 and the
    eight nonzero maps from F3² to F3. The tuple coordinates are dependent."""
    count = 0
    for source, targets in [
        (list(range(9)),[(9, lambda a,s=s:s*a%9) for s in (1,2,4,5,7,8)]
                         +[(3, lambda a,s=s:s*a%3) for s in (1,2)]),
        (list(product(range(3),repeat=2)),
         [(3,lambda x,i=i,j=j:(x[0]*i+x[1]*j)%3)
          for i,j in product(range(3),repeat=2) if (i,j)!=(0,0)])]:
        for u in (0,1,2):
            outcomes = list(product(source,repeat=u))
            for mode in ('point','uniform','unequal'):
                weights = [int(i==len(outcomes)//2) if mode=='point' else
                           (1 if mode=='uniform' else (3*i*i+i+2)%13)
                           for i in range(len(outcomes))]
                W = sum(weights)
                tv = sum(abs(Fraction(w,W)-Fraction(1,len(outcomes))) for w in weights)/2
                for q,f in targets:
                    hist = dict.fromkeys(product(range(q),repeat=u),0)
                    images = [tuple(map(f,x)) for x in outcomes]
                    for image,w in zip(images,weights):
                        hist[image] += w
                    excess = sum((Fraction(w,W)-Fraction(1,q**u))**2 for w in hist.values())
                    killed = sum(weights[i]*weights[j] for i,j in product(range(len(outcomes)),repeat=2)
                                 if images[i] == images[j])
                    assert excess == Fraction(killed,W**2)-Fraction(1,q**u)
                    assert 0 <= excess <= 2*tv
                    count += 1
    return count


if __name__ == '__main__':
    print('Signed determinant identities:', sum(minor_invariance(n) for n in (4,5)))
    print('Oriented placements on the 14-vertex order-three example:', orbit_moments())
    print('Exact scalar kernel and rank-gap tests:', scalar_moments())
    print('Conditional collision tests:', conditional_collision())
