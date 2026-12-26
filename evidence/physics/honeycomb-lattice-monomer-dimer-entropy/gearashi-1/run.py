"""Unit-weight matchings on a honeycomb half-plane. See README.md."""
from fractions import Fraction
from math import ceil, floor
import json
import numpy as np


def step(v, i, reverse):
    # Slices in mask order 00, 10, 01, 11 (bit i written first).
    view = v.reshape(-1, 4, 1 << i)
    a, b, c, d = (view[:, k, :] for k in range(4))
    if reverse:
        p, q = a + b + c, c + d
        a[:], b[:], c[:], d[:] = a + p, p, c + q, q
    else:
        p, q = a + b, c + d
        a[:], b[:], c[:], d[:] = a + p, p, c + q + p, q


def end(v, upper, reverse):
    # Last A in a column. The upper patch has an extra B leaf.
    a, b = np.split(v, 2, axis=-1)
    p = a + b
    if not upper:
        a[:], b[:] = a + p, p
    elif reverse:
        a[:], b[:] = a + a + p, a + p
    else:
        a[:], b[:] = a + p + p, p


BITS = 44
B = 1 << BITS


def normalize(v):
    # Each row is a limb, least significant first. Carry before shifting.
    for r in (0, 1):
        v[r+1] += v[r] >> BITS
        v[r] &= B-1
    shift = max(0, int(v[2].max()).bit_length() - BITS)
    assert shift <= 18
    # Every nonzero entry must retain at least B^2 after the shift.
    if v[2].min() < (1 << shift):
        small = v[2] < (1 << shift)
        assert not v[:, small].any()
    for r in (0, 1):
        v[r] >>= shift
        v[r] |= (v[r+1] & ((1 << shift)-1)) << (BITS-shift)
    v[2] >>= shift


def propagate(v, w, length, upper, reverse):
    # Apply at most seven gates before carrying.
    pending = 0
    columns = range(length, -1, -1) if reverse else range(-length, 0)
    for j in columns:
        # At column zero leave the root (bit zero) for the final contraction.
        bits = range(w-1, -1 if j else 0, -1) if reverse else range(w)
        for i in bits:
            if i == w-1:
                end(v, upper, reverse)
            else:
                step(v, i, reverse)
            pending += 1
            if pending == 7:
                normalize(v)
                pending = 0
    if pending:
        normalize(v)
    # Reassemble in arbitrary-precision Python integers.
    result = v[2].astype(object)
    for r in (1, 0):
        result *= B
        result += v[r].astype(object)
    return result


def counts(w, length, upper):
    assert w >= 2 and length >= 1
    # The left vector omits the unused bit for i=0.
    f = np.zeros((3, 1 << (w-1)), dtype=np.uint64)
    f[2, 0 if upper else -1] = B//2
    left = propagate(f, w-1, length, upper, False)
    g = np.zeros((3, 1 << w), dtype=np.uint64)
    if upper:
        g[2] = B//2
    else:
        g[2, 0] = B//2
    right = propagate(g, w, length, upper, True)
    # At the root: unmatched, private leaf, next column, or next row.
    den = left @ right[::2]
    num = 2*den + left @ right[1::2] + left[::2] @ right[2::4]
    assert isinstance(num, int) and isinstance(den, int) and den < num <= 4*den
    return num, den


def half_log(num, den, upper):
    # atanh(t) = log(num/den) / 2
    t = Fraction(num-den, num+den)
    assert 0 < t < 1
    p = t
    total = Fraction(0)
    for k in range(60):
        total += p / (2*k+1)
        p *= t*t
    if upper:
        total += p / (121*(1-t*t))
    return total


def enclosure(w, length):
    # Total number of common right shifts, counting both directions.
    cuts = ((w-1)*length + 6)//7 + (w*(length+1) - 1 + 6)//7
    scale = B*B
    assert cuts < scale
    n, d = counts(w, length, False)
    lo = half_log(n*(scale-cuts), d*scale, False)
    n, d = counts(w, length, True)
    hi = half_log(n*scale, d*(scale-cuts), True)
    assert 0 < lo < hi < 1
    return lo, hi


def main():
    # Regression test against direct enumeration on a patch with eight A vertices.
    for upper, a, b in [(False, 1219, 394), (True, 30107, 9216)]:
        n, d = counts(2, 2, upper)
        assert n*b == d*a

    lower, upper = enclosure(21, 25)
    a = floor(lower * 10**24)
    b = ceil(upper * 10**24)
    print(json.dumps({"interval": [f"0.{a:024d}", f"0.{b:024d}"]}))


if __name__ == "__main__":
    main()
