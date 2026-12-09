#!/usr/bin/env python3
"""Zero-dependency independent verifier for RotgeTenenbaumAllKInfinite.lean.

Checks:
1. Exact prime factorizations and primality of n0 and p0.
2. Exhaustive enumeration of ALL sorted 3-boxes of volume n0 (confirming exact tie at S3).
3. Exhaustive enumeration of ALL sorted 4-boxes of volume N4 = p0 * n0 (confirming exact tie at S4).
4. Exhaustive verification of the Case 1b AM-GM inequalities (r = 1..9) and Case 2a / 2b bounds.
5. Explicit symbolic check of the k-dimensional surface-area formula for k = 3..12.
6. Explicit check of prime-power lift scaling on small primes q > S_k.
"""
from __future__ import annotations

import itertools
import math
import sys

N0 = 218877193308559788381
P0 = 6026543
B1 = (4776809, 6525503, 7021803)
B2 = (4854711, 6147961, 7333411)
S3 = 110533689768463
PRIMES_N0 = [3, 19, 71, 109, 131, 457, 661, 3541, 3541]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def half_surface(box: tuple[int, ...] | list[int]) -> int:
    prod = math.prod(box)
    total = 0
    for x in box:
        assert prod % x == 0
        total += prod // x
    return total


def all_divisors_from_primes(primes: list[int]) -> list[int]:
    counts: dict[int, int] = {}
    for p in primes:
        counts[p] = counts.get(p, 0) + 1
    divs = [1]
    for p, e in counts.items():
        new_divs = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                new_divs.append(d * pe)
            pe *= p
        divs = new_divs
    return sorted(divs)


def main() -> None:
    # 1. Primality and exact products
    for p in set(PRIMES_N0):
        assert is_prime(p), f"{p} not prime"
    assert math.prod(PRIMES_N0) == N0
    assert is_prime(P0), f"p0={P0} not prime"
    assert N0 % P0 != 0
    assert B1[0] <= P0 <= B1[1] <= B1[2]
    assert B2[0] <= P0 <= B2[1] <= B2[2]
    assert math.prod(B1) == N0 and half_surface(B1) == S3
    assert math.prod(B2) == N0 and half_surface(B2) == S3
    assert B1 != B2

    # 2. Exhaustive k = 3 check for n0
    divs_n0 = all_divisors_from_primes(PRIMES_N0)
    assert len(divs_n0) == 2**7 * 3 == 384
    min_s3 = None
    min_boxes3 = []
    for x in divs_n0:
        if x * x * x > N0:
            break
        rem = N0 // x
        for y in divs_n0:
            if y < x:
                continue
            if y * y > rem:
                break
            if rem % y != 0:
                continue
            z = rem // y
            if z < y:
                continue
            s = x * y + y * z + z * x
            if min_s3 is None or s < min_s3:
                min_s3 = s
                min_boxes3 = [(x, y, z)]
            elif s == min_s3:
                min_boxes3.append((x, y, z))
    assert min_s3 == S3, f"Expected S3={S3}, got {min_s3}"
    assert sorted(min_boxes3) == sorted([B1, B2]), f"Unexpected minimizers: {min_boxes3}"
    print(f"[PASS] k=3 exhaustive check: n0={N0}, exact 2 minimizers at S3={S3}")

    # 3. Exhaustive k = 4 check for N4 = p0 * n0
    N4 = P0 * N0
    S4 = P0 * S3 + N0
    C1_4 = (B1[0], P0, B1[1], B1[2])
    C2_4 = (B2[0], P0, B2[1], B2[2])
    assert math.prod(C1_4) == N4 and half_surface(C1_4) == S4
    assert math.prod(C2_4) == N4 and half_surface(C2_4) == S4

    divs_n4 = all_divisors_from_primes(PRIMES_N0 + [P0])
    assert len(divs_n4) == 768
    min_s4 = None
    min_boxes4 = []
    count_4 = 0
    for a in divs_n4:
        if a**4 > N4:
            break
        rem1 = N4 // a
        for b in divs_n4:
            if b < a:
                continue
            if b**3 > rem1:
                break
            if rem1 % b != 0:
                continue
            rem2 = rem1 // b
            for c in divs_n4:
                if c < b:
                    continue
                if c * c > rem2:
                    break
                if rem2 % c != 0:
                    continue
                d = rem2 // c
                if d < c:
                    continue
                count_4 += 1
                s = N4 // a + N4 // b + N4 // c + N4 // d
                if min_s4 is None or s < min_s4:
                    min_s4 = s
                    min_boxes4 = [(a, b, c, d)]
                elif s == min_s4:
                    min_boxes4.append((a, b, c, d))
    assert min_s4 == S4, f"Expected S4={S4}, got {min_s4}"
    assert sorted(min_boxes4) == sorted([C1_4, C2_4]), f"Unexpected 4D minimizers: {min_boxes4}"
    print(
        f"[PASS] k=4 exhaustive check ({count_4} sorted 4-boxes): "
        f"N4={N4}, exact 2 minimizers at S4={S4}"
    )

    # 4. All-k lifting inequalities (Case 1b, Case 2a, Case 2b)
    for r in range(1, 10):
        lhs = (P0 * S3 + r * N0) ** 3
        rhs = 27 * (P0**3) * (3**r) * (N0**2)
        assert lhs <= rhs, f"Case 1b failed at r={r}"
    assert 121632 * (P0 * S3 + 21 * N0) <= P0 * N0
    assert N0 < 121633**4
    assert P0 * S3 <= 4 * N0
    print("[PASS] Case 1b (r=1..9), Case 2a (d_min <= 121632), Case 2b arithmetic verified")

    # 5. Formula check for k = 3..12
    for k in range(3, 13):
        t = k - 3
        c1 = [B1[0]] + [P0] * t + [B1[1], B1[2]]
        c2 = [B2[0]] + [P0] * t + [B2[1], B2[2]]
        assert c1 == sorted(c1) and c2 == sorted(c2) and c1 != c2
        assert math.prod(c1) == P0**t * N0 == math.prod(c2)
        expected = S3 if t == 0 else P0 ** (t - 1) * (P0 * S3 + t * N0)
        assert half_surface(c1) == expected == half_surface(c2)
    print("[PASS] Explicit k=3..12 families verified (sorted, distinct, equal volume & half-surface)")

    # 6. Prime-power lift sanity check on small k=3 example: q > S3
    q = S3 + 2
    while not is_prime(q):
        q += 2
    assert q > S3 and (P0 * N0) % q != 0
    d1_scaled = tuple(q * x for x in B1)
    d2_scaled = tuple(q * x for x in B2)
    assert math.prod(d1_scaled) == q**3 * N0 == math.prod(d2_scaled)
    assert half_surface(d1_scaled) == q**2 * S3 == half_surface(d2_scaled)
    print(f"[PASS] Prime-power lift verified at next prime q={q} > S3")


if __name__ == "__main__":
    main()
