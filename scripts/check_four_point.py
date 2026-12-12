"""Check constants, first variations, quadratic certificates and the exhaustive cover."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import subprocess
import sys


def require(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")


@dataclass(frozen=True)
class Jet:
    """a + b sqrt(3) + (c + d sqrt(3)) e, where e^2 = 0."""
    a: F = 0
    b: F = 0
    c: F = 0
    d: F = 0

    def __add__(self, y):
        if not isinstance(y, Jet):
            y = Jet(y)
        return Jet(self.a + y.a, self.b + y.b, self.c + y.c, self.d + y.d)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.a, -self.b, -self.c, -self.d)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if not isinstance(y, Jet):
            y = Jet(y)
        a, b, c, d = self.a, self.b, self.c, self.d
        return Jet(a*y.a + 3*b*y.b, a*y.b + b*y.a,
                   a*y.c + c*y.a + 3*(b*y.d + d*y.b),
                   a*y.d + b*y.c + c*y.b + d*y.a)

    __rmul__ = __mul__

    def __pow__(self, n):
        require(n in (2, 3))
        return self*self if n == 2 else self*self*self

    def root(self):
        require(self.b == self.d == 0 and self.a in (3, 4))
        if self.a == 4:
            return Jet(2, 0, self.c*F(1, 4))
        return Jet(0, 1, 0, self.c*F(1, 6))


octant = Jet(F(52, 5), -6)
weights = [
    Jet(F(14441604286383333, 117963139750000000000), -F(10672143, 150992818880)),
    Jet(F(417, 10**12)),
    Jet(-F(2669332187876313, 7217257000000000000), F(98633, 461904448)),
    Jet(F(48749998317, 5569600000000000), -F(9, 1782272)),
    Jet(F(187, 10**11)),
]


def check_constants():
    lo = F(17320508075688772935274463415058723669428, 10**40)
    hi = lo + F(1, 10**40)
    require(0 < lo and lo**2 < 3 < hi**2)
    codes = [554494325270139, 93340072300819, 10502543057902,
             5849522411078, 163107065958245, 47097735055819]
    anchors = [octant] + [w*F(2**20, 3) for w in weights]
    for number, code in zip(anchors, codes):
        for s in (lo, hi):
            require(0 < code < (number.a + number.b*s)*2**56 < code + 1)
    require(octant * 15 * Jet(2, 1)**3 == Jet(6))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def cross(x, y):
    return tuple(x[i-2]*y[i-1] - x[i-1]*y[i-2] for i in range(3))


def third(t, x, y, det):
    s, p, q, r = x+y, x*y, x*x+y*y, x**3+y**3
    return (
        (205 + 168*t - 270*s - 500*p + 457*t*s + 47*t*t)*det,
        (49 + 21*t - 295*s + 500*p + 334*t*s + 88*t*t)*det,
        (111 + 500*t - 167*s + 32*p - 333*t*s + 342*t*t)*det,
        136*q + 11*t*s + 108*r - 30*t*q - 69*p*s + 181*t*p + 500*det**2
        - 206*p*p + 179*s*det**2 + 38*t*det**2 + 24*t*r - 133*t*t*q + 120*t*t*p,
        45*q - 81*t*s + 39*r + 277*t*q + 27*s*p + 188*t*p + 12*det**2
        - p*p + 108*s*det**2 - 497*t*det**2 - 110*t*r - 149*t*t*q - 500*t*t*p,
    )


def check_jet(square, axis):
    u, v, t, s, w = (Jet(0, 0, int(i == axis)) for i in range(5))
    # First jets of the four vertices in the midpoint parametrization.
    a, b, c = (2*u, 2*v, 1), (2*u, 2*v, -1), (1, 0, 2*t)
    d = (-1, -w, 2*s) if square else (-2*w, 1, 2*s)
    pts = [a, b, c, d]
    phi = octant
    for i, j in combinations(range(4), 2):
        x, y = pts[i], pts[j]
        z = dot(x, y)
        edge = [0, 0, 0, -1056 - 56*z + 921*z*z - 79*z**3,
                -36 - 12*z - 12*z*z - 36*z**3]
        m, n = [third(z, dot(x, p), dot(y, p), dot(cross(x, y), p))
                for k, p in enumerate(pts) if k != i and k != j]
        for weight, e, f, g in zip(weights, edge, m, n):
            phi -= weight * ((e + 2*(f + g))**2 - 2*(f - g)**2) * F(1, 3)
    area = Jet()
    for x, y, z in combinations(pts, 3):
        normal = cross(sub(y, x), sub(z, x))
        area += dot(normal, normal).root()
    det = dot(sub(b, a), cross(sub(c, a), sub(d, a)))
    require(phi * area**3 - det**2 == Jet())


def check_local(line, index):
    fields = line.split()
    require(fields[:2] == ["local", str(index)] and len(fields) == 18)
    err, *coeff = map(int, fields[2:])
    require(err >= 0)
    # The represented quadratic form minus err times the identity.
    matrix = [[F(0) for _ in range(5)] for _ in range(5)]
    for i in range(5):
        for j in range(i, 5):
            value = coeff.pop(0)
            matrix[i][j] = matrix[j][i] = F(value-err) if i == j else F(value, 2)
    for i in range(5):
        pivot = matrix[i][i]
        require(pivot > 0)
        for j in range(i+1, 5):
            for k in range(i+1, 5):
                matrix[j][k] -= matrix[j][i]*matrix[i][k]/pivot


def main():
    check_constants()
    for square in (False, True):
        for axis in range(5):
            check_jet(square, axis)
    print("Exact constants and both first jets verified.", flush=True)
    result = subprocess.run([Path(sys.argv[1]).resolve()], text=True,
                            stdout=subprocess.PIPE, check=True)
    lines = result.stdout.splitlines()
    for index in (0, 1):
        check_local(lines[index], index)
        print(lines[index])
    require(lines[-1].startswith("DONE ") and " fail 0 " in lines[-1])
    print(lines[-1])
    print("Both local forms are positive definite after subtracting the error bound.")


if __name__ == "__main__":
    main()
