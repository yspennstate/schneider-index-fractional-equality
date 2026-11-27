"""Exact check of the two planar examples (Fractions only).

A set is a finite union of convex polygons, each given by its vertices.
For a direction u, the exposed face of the set lies on a line; it is
parametrised by p -> p.v with v = u rotated by 90 degrees, and stored as a
union of closed intervals. Exposed faces add under Minkowski sums, and the
Schneider index of a compact set on a line is (largest gap)/(hull length).
"""
from fractions import Fraction as F
from itertools import product

def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]

def face(pieces, u):
    m = max(dot(p, u) for P in pieces for p in P)
    v = (-u[1], u[0])
    out = []
    for P in pieces:
        top = [dot(p, v) for p in P if dot(p, u) == m]
        if top:
            out.append((min(top), max(top)))
    return merge(out)

def merge(iv):
    iv = sorted(iv)
    res = []
    for a, b in iv:
        if res and a <= res[-1][1]:
            res[-1] = (res[-1][0], max(res[-1][1], b))
        else:
            res.append((a, b))
    return res

def msum(X, Y):
    return merge([(a + c, b + d) for (a, b), (c, d) in product(X, Y)])

def index1d(X):
    L = X[-1][1] - X[0][0]
    if L == 0:
        return F(0)
    G = max([X[i + 1][0] - X[i][1] for i in range(len(X) - 1)] or [0])
    return F(G) / F(L)

def face_of_sum(sets, u):
    X = [(F(0), F(0))]
    for s in sets:
        X = msum(X, face(s, u))
    return X

A1 = [[(F(0), F(0)), (F(0), F(1))], [(F(2), F(0)), (F(2), F(1))]]
T = [[(F(0), F(0)), (F(1), F(0)), (F(0), F(1))]]
NORMALS = {"up": (0, 1), "right": (1, 0), "down": (0, -1), "left": (-1, 0), "hyp": (1, 1)}
ROWS = [(0, 1), (1, 2), (0, 2)]      # pairs, weight 1/2 each

def is_segment(s, u):
    # conv(A_i)_u = conv((A_i)_u) has positive length
    X = face(s, u)
    return X[-1][1] > X[0][0]

def crit(inputs, h_rows):
    for u in NORMALS.values():
        J = {i for i, s in enumerate(inputs) if is_segment(s, u)}
        if all(J <= set(S) or not (J & set(S)) for S in ROWS) and all(
                index1d(face_of_sum([inputs[i] for i in S], u)) == h
                for S, h in zip(ROWS, h_rows)):
            return True
    return False

def run(name, inputs, h_rows, h_full):
    print(name)
    lhs = h_full
    rhs = sum(F(1, 2) * h for h in h_rows)
    print("  h rows", [str(h) for h in h_rows], "full", h_full, "rhs", rhs,
          "equality" if lhs == rhs else "strict")
    for nm, u in NORMALS.items():
        J = {i for i, s in enumerate(inputs) if is_segment(s, u)}
        a = all(J <= set(S) or not (J & set(S)) for S in ROWS)
        cS = [index1d(face_of_sum([inputs[i] for i in S], u)) for S in ROWS]
        b = all(c == h for c, h in zip(cS, h_rows))
        cf = index1d(face_of_sum(inputs, u))
        print("  %-5s J=%s (a)=%s face indices %s full face %s (b)=%s"
              % (nm, sorted(i + 1 for i in J), a, [str(c) for c in cS], cf, b))
    return lhs == rhs

# Row and full indices. Lower bounds are face indices (c(A_u) <= c(A));
# upper bounds: c(A+B) <= max(c(A), c(B)) (Fradelizi-Madiman-Marsiglietti-
# Zvavitch), c(A1) = 1 and c(A1+A1) = 1/2 directly (product sets, below), c(T) = 0.
def check_product(cols, height):
    # {cols} x [0,height] + lam * hull is convex iff lam*width >= every gap
    width = cols[-1] - cols[0]
    gap = max(cols[i + 1] - cols[i] for i in range(len(cols) - 1))
    return F(gap) / F(width)
assert check_product([0, 2], 1) == 1 and check_product([0, 2, 4], 2) == F(1, 2)

max_face = lambda sets: max(index1d(face_of_sum(sets, u)) for u in NORMALS.values())
# example 1: A2 = A3 = T
e1 = [A1, T, T]
assert max_face([A1, T]) == 1          # = upper bound max(c(A1), c(T)) = 1
assert max_face(e1) == 1               # = upper bound max(c(A1), 0) = 1
ok1 = run("example 1 (A1, T, T)", e1, [F(1), F(0), F(1)], F(1))
# example 2: A3 = A1
e2 = [A1, T, A1]
assert max_face([A1, A1]) == F(1, 2)
assert max_face(e2) == F(1, 2)         # = upper bound max(c(A1+A1), c(T)) = 1/2
ok2 = run("example 2 (A1, T, A1)", e2, [F(1), F(1), F(1, 2)], F(1, 2))
assert ok1 and not ok2
c1, c2 = crit(e1, [F(1), F(0), F(1)]), crit(e2, [F(1), F(1), F(1, 2)])
print("criterion holds: example 1", c1, "example 2", c2)
assert c1 and not c2

# Upper bounds used for the typed-in indices (c(T) = 0, T convex):
cA1, cA1A1 = check_product([0, 2], 1), check_product([0, 2, 4], 2)
assert max_face([A1, T]) == max(cA1, 0)          # c(A1+T) = 1
assert max_face([T, T]) == 0                     # T+T convex
assert max_face([A1, A1]) == cA1A1               # c(A1+A1) = 1/2
assert max_face(e1) == max(cA1, 0)               # c(A1+T+T) <= max(c(A1), c(T+T))
assert max_face(e2) == max(cA1A1, 0)             # c(A1+T+A1) <= max(c(A1+A1), c(T))

# J read on the face of the set instead of the hull: the criterion would
# then pass on example 2 at the up normal although the inequality is strict.
def is_segment_setface(s, u):
    X = face(s, u)
    return len(X) == 1 and X[0][1] > X[0][0]
u = NORMALS["up"]
J = {i for i, s in enumerate(e2) if is_segment_setface(s, u)}
a = all(J <= set(S) or not (J & set(S)) for S in ROWS)
b = all(index1d(face_of_sum([e2[i] for i in S], u)) == h
        for S, h in zip(ROWS, [F(1), F(1), F(1, 2)]))
print("set-face J on example 2, up normal: J =", sorted(J), "(a)", a, "(b)", b)
assert J == set() and a and b
print("all checks pass")
