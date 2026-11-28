"""Finite integer inequalities and the three-offset obstruction in Conjecture 4.2."""
from math import lcm


def offsets(upper, max_index=52, steps=13):
    signatures = {sum(1 << (d-1) for d in range(1,steps+1)
                      if z%d == 0 and 1 <= z//d <= max_index)
                  for z in range(1,upper+1)}
    return signatures


def main():
    target=(1<<13)-1
    short=offsets(52)
    long=offsets(52*13)
    pairs={a|b for a in long for b in long}
    assert all((a|pair) != target for a in short for pair in pairs)
    print(f"Three-offset test: {len(short)} short signatures, {len(long)} long signatures, "
          f"{len(pairs)} pairs, zero complete triples.")
    for p in (59,61,67):
        s=(p-1)//3
        assert lcm(*range(1,s+1)) > (p-1)**3*s*s
    for s in range(23,41):
        assert lcm(*range(1,s+1)) > (3*s+2)**5
    assert 2**41 > 42*(3*41+2)**5
    assert 43*128**5 < 2*42*125**5
    print("All finite least-common-multiple inequalities and induction bounds hold.")


if __name__ == '__main__':
    main()
