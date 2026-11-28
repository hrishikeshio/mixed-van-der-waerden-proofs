"""Finite arithmetic in the gap-p propagation proof of MRST Conjecture 4.1.

All computations use Python's standard library and integer arithmetic. The
input cases from the original Table 3 and HBreitkreutz's certificate archive
are listed separately from the offset calculation.
"""

from math import isqrt, lcm


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def run_size(p):
    # At least p-3 singleton rows lie in at most three nonempty runs.
    return (p - 3 + 2) // 3


def forward_mask(z, p, s):
    return sum(1 << (d - 1) for d in range(1, s + 1)
               if z % d == 0 and 1 <= z // d <= p - 1)


def away_mask(z, s):
    return sum(1 << (d - 1) for d in range(1, s + 1) if z in (d, 2*d))


def maximal_masks(offsets, p, s):
    representatives = {forward_mask(z, p, s): z for z in offsets}
    return [(mask, z) for mask, z in representatives.items()
            if not any(other != mask and (other & mask) == mask
                       for other in representatives)]


def a_cover(p):
    s = run_size(p)
    all_steps = (1 << s) - 1
    short = maximal_masks(range(1, p + 2), p, s)
    long = maximal_masks(range(1, (p - 1)*s + 1), p, s)
    # The away-row representative might cover none, a singleton, or the pair
    # {z/2,z}. Record every subset of its mask; at most four per offset.
    subsets = {0: 0}
    for z in range(1, 2*s + 1):
        mask = away_mask(z, s)
        subset = mask
        while subset:
            subsets[subset] = z
            subset = (subset - 1) & mask
    for a, u in short:
        for b, v in long:
            for c, w in long:
                missing = all_steps & ~(a | b | c)
                if missing in subsets:
                    t = subsets[missing]
                    # Recheck the explicit four offsets against the definition.
                    assert all(any(z % d == 0 and 1 <= z//d <= p-1 for z in (u,v,w))
                               or t in (d, 2*d) for d in range(1,s+1))
                    return u, v, w, t
    return None


def product_bound(s):
    # p≤3s+2, and the four factors bound the four useful, positive offsets.
    return (3*s + 3) * (2*s) * ((3*s + 1)*s)**2


def main():
    eligible = [p for p in range(5, 75) if is_prime(p) and not is_prime(p + 2)]
    assert eligible == [7, 13, 19, 23, 31, 37, 43, 47, 53, 61, 67, 73]
    below = set(p for p in eligible if p < 53)
    original_table = {7}
    archived = {13, 19, 23, 31, 37, 43, 47, 53, 61}
    assert below <= original_table | archived
    for p in eligible:
        s = run_size(p)
        assert p % 3 in (1, 2) and s == p // 3
        witnesses = a_cover(p)
        if p >= 53:
            assert witnesses is None
        print(f'p={p:2}  singleton rows={s:2}  four-offset cover={witnesses}')

    for s in range(25, 45):
        assert product_bound(s) < lcm(*range(1, s + 1))
    assert 2**45 > 46 * product_bound(45)
    assert 46**7 < 2 * 45**7
    # F(s)=(s+1)product_bound(s) has nonnegative coefficients and degree 7.
    # For s>=45, each monomial grows by at most (46/45)^7<2 per step.
    # Thus 2^s>F(s) for every s>=45. Since 2^s<=(s+1)lcm(1,...,s),
    # the desired product bound follows for all s>=25.
    print('All required four-offset obstructions hold for eligible p >= 53.')


if __name__ == '__main__':
    main()
