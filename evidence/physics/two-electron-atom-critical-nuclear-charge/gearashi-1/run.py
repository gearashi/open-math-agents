"""Two-electron threshold. Standard library only. See README for the proof."""
from collections import Counter
from decimal import Decimal, localcontext
from functools import cache
from itertools import product
import json
from math import factorial

L = 20
K = 8 * L * L
S = 10**130


# An exponential block has rate p/L in x, y, z. Dictionary keys are powers.
def add(u, v):
    return tuple(i+j for i, j in zip(u, v))


def times(n, f):
    return {i: n*v for i, v in f.items() if n and v}


def plus(*fs):
    h = Counter()
    for f in fs:
        h.update(f)
    return times(1, h)


def mul(f, g):
    h = Counter()
    for (i, j, k), v in f.items():
        for (l, m, n), w in g.items():
            h[i+l, j+m, k+n] += v*w
    return times(1, h)


def swap(f):
    return {(j, i, k): v for (i, j, k), v in f.items()}


x, y, z = ({i: 1} for i in [(1, 0, 0), (0, 1, 0), (0, 0, 1)])
a, b, c = plus(x, z), plus(y, z), plus(x, y)
ab, bc = mul(a, b), mul(b, c)
cross = plus(mul(b, b), mul(c, c), times(-1, mul(a, a)))


def action(p, f):
    # D = K abc (H_1 + 1/2). Return X, Y such that Df = a X + b Y.
    def derivative(g, signs):
        h = Counter()
        for d, sign in enumerate(signs):
            for i, v in g.items():
                h[i] -= sign*p[d]*v
                if i[d]:
                    j = list(i)
                    j[d] -= 1
                    h[tuple(j)] += sign*L*i[d]*v
        return times(1, h)

    def da(g):
        return derivative(g, (1, -1, 1))

    def db(g):
        return derivative(g, (-1, 1, 1))

    def dc(g):
        return derivative(g, (1, 1, -1))

    fa, fb, fc = da(f), db(f), dc(f)
    lap = plus(da(fa), db(fb), times(2, dc(fc)))
    X = plus(mul(bc, plus(times(4*L*L, f), times(-1, lap))),
             times(-4*L, mul(c, fb)), times(-8*L, mul(b, fc)),
             times(-1, mul(cross, db(fc))),
             times(8*L*L, mul(plus(b, times(-1, c)), f)))
    Y = plus(times(-4*L, mul(c, fa)), times(-1, mul(swap(cross), da(fc))),
             times(-8*L*L, mul(c, f)))
    return X, Y


@cache
def moment(p, i):
    # floor(S times the integral of one exponential monomial)
    P, Q, R = p
    u, v, w = i
    return (S * factorial(u)*factorial(v)*factorial(w)*L**(u+v+w+3)
            // (P**(u+1)*Q**(v+1)*R**(w+1)))


def basis():
    scales = [
        (20, 1, 6),
        (20, 4, 7),
        (20, 10, 8),
        (20, 20, 9),
        (36, 36, 8),
        (78, 78, 7),
        (178, 178, 6),
        (462, 462, 5),
        (1350, 1350, 4),
    ]
    for P, Q, d in scales:
        for i in product(range(d+1), repeat=3):
            if sum(i) <= d and (P != Q or i[0] <= i[1]):
                yield (P, Q, P+Q), i


def trial():
    # Only a search. The witness is checked anew once it is integral.
    B = list(basis())
    rows = [[]]
    seed = 911028224077
    for j, (q, k) in enumerate(B):
        # First column: overlap with a smooth reference function.
        r = add(q, (20, 4, 24))
        s = add(q, (4, 20, 24))
        rows.append([Decimal(sum(moment(r, add(k, h)) + moment(s, add(k, h))
                                 for h in ab))])
        f = {k: 1}
        X, Y = action(q, f)
        g = plus(times(seed, plus(mul(a, X), mul(b, Y))),
                 times(K*(10**12-seed), mul(ab, f)))
        terms = list(g.items())
        for p, (l, m, n) in B[:j+1]:
            r = add(q, p)
            s = add(q, (p[1], p[0], p[2]))
            val = sum(v*(moment(r, (i+l, h+m, w+n)) + moment(s, (i+m, h+l, w+n)))
                      for (i, h, w), v in terms)
            rows[-1].append(Decimal(val))
    # Solve with the overlap as right hand side by symmetric elimination.
    with localcontext() as ctx:
        ctx.prec = 68
        for j in range(len(B), 0, -1):
            row = rows[j]
            for i in range(1, j):
                factor = -row[i]/row[j]
                old = rows[i]
                for t in range(i+1):
                    old[t] = factor.fma(row[t], old[t])
        coeff = [Decimal(1)]
        for row in rows[1:]:
            coeff.append(-sum(v*w for v, w in zip(row, coeff))/row[len(coeff)])
        blocks = {}
        for (p, (i, j, k)), v in zip(B, coeff[1:]):
            n = round(v*10**52)
            for q, h in [(p, (i, j, k)), ((p[1], p[0], p[2]), (j, i, k))]:
                blocks.setdefault(q, Counter())[h] += n
        return blocks


# Bounds below are integer multiples of 1/S. All rates are positive.
def ceildiv(n, d):
    return -((-n)//d)


@cache
def divided(P, R, i, j):
    # x^i z^j / (x+z), with rates P/L and R/L.
    if P < R:
        return divided(R, P, j, i)
    if P == R:
        num = S*factorial(i)*factorial(j)*L**(i+j+1)
        den = (i+j+1)*P**(i+j+1)
        return num//den, ceildiv(num, den)
    if i+j == 0:
        # Horner bounds for sum_{k>=0} ((P-R)/P)^k / (k+1).
        lo, hi = 0, ceildiv(S*P, R)
        for k in range(400*P//R, -1, -1):
            lo = S//(k+1) + (P-R)*lo//P
            hi = ceildiv(S, k+1) + ceildiv((P-R)*hi, P)
        return L*lo//P, ceildiv(L*hi, P)
    u, v = (i-1, j) if i else (i, j-1)
    lo, hi = divided(P, R, u, v)
    J = S*factorial(u)*factorial(v)*L**(u+v+2) // (P**(u+1)*R**(v+1))
    if i:
        return ((i+j)*L*lo-R*(J+1))//(P-R), ceildiv((i+j)*L*hi-R*J, P-R)
    return (P*J-(i+j)*L*hi)//(P-R), ceildiv(P*(J+1)-(i+j)*L*lo, P-R)


def integral(p, f, over_a=False):
    P, Q, R = p
    low = high = 0
    for (i, j, k), v in f.items():
        if over_a:
            lo, hi = divided(P, R, i, k)
            n, d = factorial(j)*L**(j+1), Q**(j+1)
            lo, hi = lo*n//d, ceildiv(hi*n, d)
        else:
            lo = moment(p, (i, j, k))
            hi = lo+1
        low += v*(lo if v > 0 else hi)
        high += v*(hi if v > 0 else lo)
    return low, high


def certify(blocks):
    # N, K M and K^2 Q, all times the same positive factor S.
    data = [(p, f, *action(p, f)) for p, f in blocks.items()]
    N = M = Q = 0
    for p, f, X, Y in data:
        for q, g, U, V in data:
            r = add(p, q)
            N += integral(r, mul(ab, mul(f, g)))[1]
            M -= integral(r, mul(f, plus(mul(a, U), mul(b, V))))[1]
            Q += 2*integral(r, mul(X, V))[1]
            Q += integral(r, mul(b, mul(Y, V)), True)[1]
            Q += integral((r[1], r[0], r[2]), swap(mul(a, mul(X, U))), True)[1]
    return N, M, Q


def calibration():
    # For this 1s product A f = (1/c - 1/2) f.
    n, m, q = certify({(L, L, 2*L): {(0, 0, 0): 1}})
    assert 0 <= n - 5*S//128 < 10**15
    assert 0 <= -K*S//128 - m < 10**15
    assert 0 <= q - 11*K*K*S//1024 < 10**15


def main():
    calibration()
    blocks = trial()
    assert all(min(p) > 0 and all(type(v) is int for v in f.values())
               for p, f in blocks.items())
    n, m, q = certify(blocks)
    assert min(n, m, q) > 0
    scale = 10**15
    lo = scale*K*m // (K*m + q)
    hi = scale*K*n // (K*n + m) + 1
    assert 0 < lo < hi < scale
    assert lo*(K*m + q) <= scale*K*m and hi*(K*n + m) > scale*K*n
    print(json.dumps({"interval": [f"0.{lo:015d}", f"0.{hi:015d}"]}))


if __name__ == "__main__":
    main()
