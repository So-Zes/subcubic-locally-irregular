"""Generate small port witnesses for a point or a triangle with two unmarked children.

Run python3 scripts/branch_caps.py to reproduce and compare CapData.lean.
Use --lean FILE to write the module. Each row gives the local and remote
child states for one of the two ordinary parent hues. The Lean proof does
not trust this generator. It verifies every joining edge and triangle."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path

from certificate_format import render_arrays, write_or_check
from port_relations import MISSING, RED, child_ports, local_ports, node_cap, partial_triangle


CAPS = (MISSING, RED, 1, 2, 3)


def code_port(hue, degree):
    """Use zero for an absent port and digits 1 through 9 for an occupied port."""
    return 0 if hue is None else 3 * hue + degree


def records():
    """For each ordered pair of children find the four joining ports for both parent hues."""
    degrees, states, triangle_edges = [], [], []
    for kind, left, right in product(('point', 'triangle'), CAPS, CAPS):
        degree = node_cap(kind, left, right)
        degrees.append(degree - 1)
        for hue in (0, 1):
            for a, b in product(child_ports(left), child_ports(right)):
                local = (hue, a[0], b[0])
                witness = next(((x, y) for h, x, y in local_ports(kind, local)
                                if h == degree and (a[0] is None or x != a[1])
                                and (b[0] is None or y != b[1])), None)
                if witness is None:
                    continue
                x, y = witness
                digits = [code_port(a[0], x), code_port(b[0], y), code_port(*a), code_port(*b)]
                assert all(0 <= digit < 10 for digit in digits)
                states.append(sum(z * 10**j for j, z in enumerate(digits)))
                if kind == 'triangle':
                    links = next(links for links, counts in partial_triangle(local)
                                 if counts == (degree, x, y))
                    triangle_edges.append(sum(c * 3**i for i, c in enumerate(links)))
                break
            else:
                raise AssertionError((kind, left, right, hue, degree))
    return degrees, states, triangle_edges


def check(degrees, table, triangle_edges):
    """Decode every stored digit and check its agreement with the two child responses."""
    for mode, kind in enumerate(('point', 'triangle')):
        for i, j, hue in product(range(5), range(5), range(2)):
            index = 25 * mode + 5 * i + j
            packed = table[2 * index + hue]
            digits = [(packed // 10**k) % 10 for k in range(4)]
            states = [None if x == 0 else ((x-1) // 3, 1 + (x-1) % 3) for x in digits]
            x, y, u, v = states
            for near, far, cap in ((x, u, CAPS[i]), (y, v, CAPS[j])):
                assert (near is None) == (far is None)
                if far is None:
                    assert cap == MISSING
                else:
                    assert near[0] == far[0] and near[1] != far[1]
                    assert far in child_ports(cap)
            colours = (hue, None if x is None else x[0], None if y is None else y[0])
            assert any(a == 1 + degrees[index] and (x is None or x[1] == b)
                       and (y is None or y[1] == z) for a, b, z in local_ports(kind, colours))
            if kind == 'triangle':
                code = triangle_edges[2 * (index - 25) + hue]
                links = [(code // 3**k) % 3 for k in range(3)]
                rows = [(links[k-1], links[k], colours[k]) for k in range(3)]
                assert rows[0].count(hue) == degrees[index] + 1
                for k, port in enumerate((x, y), start=1):
                    assert port is None or rows[k].count(port[0]) == port[1]
                for k, link in enumerate(links):
                    assert rows[k].count(link) != rows[(k+1) % 3].count(link)


def check_arm_orientations():
    """Match a two-port tile to a node with the marked child in either slot."""
    totals = {'point': 0, 'triangle': 0}
    for kind, cap in product(totals, CAPS):
        if kind == 'triangle' and cap == RED:
            continue
        tile = set()
        for (a, b), (c, d) in product(product(range(3), repeat=2), child_ports(cap)):
            for u, v, s in local_ports(kind, (a, b, c)):
                if c is None or s != d:
                    tile.add(((a, u), (b, v)))
        assert all((q, p) in tile for p, q in tile)
        for swap in (False, True):
            actual = set()
            for (a, b), (c, d) in product(product(range(3), repeat=2), child_ports(cap)):
                local = (a, c, b) if swap else (a, b, c)
                for u, x, y in local_ports(kind, local):
                    v, s = (y, x) if swap else (x, y)
                    if c is None or s != d:
                        actual.add(((a, u), (b, v)))
            assert actual == tile
            totals[kind] += len(actual)
    return totals


def check_star_rows():
    """Compare the pin formula with the actual star row, including absent slots."""
    total = 0
    for p, x, y in product(range(3), (None, 0, 1, 2), (None, 0, 1, 2)):
        slots = (p, x, y)
        hues = [c for c in slots if c is not None]
        for i, c in enumerate(slots):
            if c is not None:
                other = slots[:i] + slots[i+1:]
                assert other.count(c) + 1 == hues.count(c)
        total += 1
    return total


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--lean', type=Path, help='write the generated Lean file')
    args = ap.parse_args()
    ds, rows, triangle_edges = records()
    check(ds, rows, triangle_edges)
    tables = {'degree': ds, 'states': rows, 'triangleEdges': triangle_edges}
    write_or_check('CapData', render_arrays('CapData', tables, 10), args.lean)
    print('parent types', len(ds), 'complete local witnesses', len(rows),
          'internal triangle colour triples', len(triangle_edges))
    print('oriented local arm joins', check_arm_orientations())
    print('optional star rows', check_star_rows())
