"""Compute the binary pendant-cycle certificate and short ternary cycle paths.

Run python3 scripts/cycle_one_leaf.py to compare CycleBases.lean. Use
--lean FILE to write it. The Lean proof does not trust this generator.
The four closing rows are indexed by the number of intervening bare sites,
starting at one; the fifth power returns to the first."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path

from arm_certificates import SITES, bit, pack, product_mask
from certificate_format import render_arrays, write_or_check
from port_relations import closes, compose, generators


def relation(leaf):
    rows = []
    for incoming, previous in product(range(2), (1, 2, 3)):
        possible = 0
        for outgoing in range(2):
            for tail in ((0, 1) if leaf else (None,)):
                local = (incoming, outgoing, tail)
                if local.count(incoming) == previous or (leaf and local.count(tail) == 1):
                    continue
                possible |= 1 << (3*outgoing + local.count(outgoing) - 1)
        rows.append(possible)
    return tuple(rows)


def check():
    bare, attached = relation(False), relation(True)
    power = compose(bare, bare)
    seen = set()
    while power not in seen:
        assert closes(compose(power, attached))
        seen.add(power)
        power = compose(power, bare)
    return len(seen)


def port_certificate():
    """Encode the relations on the two external ports, in the Lean port order."""
    def pack(pairs):
        return sum(1 << (9*p+q) for p, q in set(pairs))

    def member(mask, p, q):
        return bool((mask >> (9*p+q)) & 1)

    def multiply(left, right):
        return pack((p, q) for p, q in product(range(9), repeat=2)
                    if any(member(left, p, z) and member(right, z, q) for z in range(9)))

    direct = pack((p, q) for p, q in product(range(6), repeat=2)
                  if p//3 == q//3 and p != q)
    bare = pack((3*c+int(c == d), 3*d+int(c == d)) for c, d in product(range(2), repeat=2))
    incoming = multiply(direct, bare)
    powers = [direct]
    for _ in range(5):
        powers.append(multiply(incoming, powers[-1]))
    assert powers[5] == powers[1] and len(set(powers[:5])) == 5
    closures = []
    for mask in powers[1:5]:
        for a, b, leaf in product(range(2), repeat=3):
            row = (a, b, leaf)
            p = 3*a + row.count(a) - 1
            q = 3*b + row.count(b) - 1
            if row.count(leaf) != 1 and member(mask, q, p):
                closures.append((p, q, leaf))
                break
        else:
            raise AssertionError(mask)
    return incoming, powers[:5], closures


def cycle_bases():
    direct = sum(1 << (9*p+q) for p, q in product(range(9), repeat=2)
                 if p//3 == q//3 and p != q)
    incoming = [pack(generators()[s]) for s in SITES]
    one = [product_mask(m, direct) for m in incoming]
    two = [product_mask(m, tail) for m, tail in product(incoming, one)]
    for a, b, p, q in product(range(5), range(5), range(9), range(9)):
        intermediate = any(bit(incoming[a], p, z) and bit(one[b], z, q) for z in range(9))
        assert bool(bit(two[5*a+b], p, q)) == intermediate
    return one, two


def write_lean(path, binary):
    incoming, powers, closures = binary
    one, two = cycle_bases()
    tables = {'oneSite': one, 'twoSites': two, 'binaryIncoming': [incoming],
              'binaryPowers': powers, 'binaryEnds': [p + 9*q for p, q, _ in closures]}
    write_or_check('CycleBases', render_arrays('CycleBases', tables, 5), path)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--lean', type=Path)
    args = parser.parse_args()
    print('binary pendant-cycle relations from length three', check())
    certificate = port_certificate()
    print('incoming, powers from zero, and closures from one', certificate)
    write_lean(args.lean, certificate)
