"""Outward-rounded fixed-point intervals and first derivatives for the flag certificate."""

from fractions import Fraction

SCALE = 10**155


class Box:
    __slots__ = ("hi", "lo")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    @classmethod
    def cast(cls, x):
        if isinstance(x, cls):
            return x
        q = Fraction(x)
        n = q.numerator * SCALE
        return cls(n // q.denominator, -((-n) // q.denominator))

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, x):
        if isinstance(x, Jet):
            return NotImplemented
        x = Box.cast(x)
        return Box(self.lo + x.lo, self.hi + x.hi)

    __radd__ = __add__

    def __sub__(self, x):
        if isinstance(x, Jet):
            return NotImplemented
        return self + -Box.cast(x)

    def __rsub__(self, x):
        return Box.cast(x) + (-self)

    def __mul__(self, x):
        if isinstance(x, Jet):
            return NotImplemented
        x = Box.cast(x)
        a, b, c, d = self.lo * x.lo, self.lo * x.hi, self.hi * x.lo, self.hi * x.hi
        return Box(min(a, b, c, d) // SCALE, -((-max(a, b, c, d)) // SCALE))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo > 0 or self.hi < 0, "interval denominator contains zero"
        return Box(SCALE**2 // self.hi, -((-(SCALE**2)) // self.lo))

    def __truediv__(self, x):
        if isinstance(x, Jet):
            return NotImplemented
        return self * Box.cast(x).reciprocal()

    def __rtruediv__(self, x):
        return Box.cast(x) * self.reciprocal()

    def mag(self):
        return max(abs(self.lo), abs(self.hi))


class Jet:
    """An interval and its interval gradient in nine independent coordinates."""

    __slots__ = ("d", "v")

    def __init__(self, v, d):
        self.v, self.d = v, d

    def __neg__(self):
        return Jet(-self.v, [-u for u in self.d])

    def __add__(self, x):
        if isinstance(x, Jet):
            return Jet(self.v + x.v, [a + b for a, b in zip(self.d, x.d)])
        return Jet(self.v + x, self.d)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        if isinstance(x, Jet):
            return Jet(
                self.v * x.v, [a * x.v + self.v * b for a, b in zip(self.d, x.d)]
            )
        return Jet(self.v * x, [a * x for a in self.d])

    __rmul__ = __mul__

    def reciprocal(self):
        v = self.v.reciprocal()
        return Jet(v, [-v * v * u for u in self.d])

    def __truediv__(self, x):
        if isinstance(x, Jet):
            return self * x.reciprocal()
        return self * Box.cast(x).reciprocal()

    def __rtruediv__(self, x):
        return self.reciprocal() * x
