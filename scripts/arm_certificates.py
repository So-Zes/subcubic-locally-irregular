"""Generate exact finite certificates for cycle and theta port relations.

A port p is 3*colour + multiplicity - 1. A relation is a natural number
with bit 9*p+q set for each allowed ordered pair (p,q). A word's relation
compares the exterior multiplicities at both ends. To append a site, compose
on the right with the transpose of its incoming transition. This identity
follows by writing the site as D*L, where both the same-colour/unequal-count
comparison D and the local relation L are symmetric.

The 123-element family covers all nonempty words and the 114-element family
covers words of length at least three. Their arrays are in ascending numeric
order. Each seed/successor contains its indicated representative. All
two-dimensional witness arrays are flattened in row-major order; letter
order is B, R, U1, U2, U3. The three-letter seed index is 25*a+5*b+c.
The left-prepending alternatives used by structural list induction are
tileSeed[9], tilePrepend[9*123], and longPrepend[5*114]. The last four
tile codes are two-port triangles with third site bare, U1, U2, U3.
For theta covers, arm index zero denotes a direct edge, and index j+1 denotes
short[j]. Endpoint digits are six base-9 ports, little-endian, left first.
The triangular endpoint's actual internal edge colours come from three
base-3 digits in cyclic order 0-1, 1-2, 2-0.

Run python3 scripts/arm_certificates.py to regenerate and compare ArmData.lean.
Use --lean FILE to write the complete module. Python's standard library
suffices. The Lean proof does not trust this generator.
The generator selects small pair transversals and stores a witness for each
local tile transition. A positive tileStates[81*tag+9*p+q] is one plus
the exterior option (0 for absent, otherwise hue+1), plus four times the
three little-endian ternary internal edge colours of a triangular tile.
Use --json FILE for structured numbers or --check-json FILE to decode and
validate existing numbers. No output file is written unless requested.
"""

from argparse import ArgumentParser
from bisect import bisect_right
from collections import deque
from functools import cache
from itertools import accumulate, product
import json
from pathlib import Path
from random import Random

from certificate_format import render_arrays, write_or_check
from port_relations import (
    generators, minimal, partial_triangle, relations, threshold, triangle_rows, triangle_table,
)


WIDTH = 9
ROW = (1 << WIDTH) - 1
SITES = ('B', 'R', '1', '2', '3')


def digits(values, base):
    return sum(value * base**i for i, value in enumerate(values))


def pack(rows):
    assert len(rows) == WIDTH and all(0 <= row <= ROW for row in rows)
    return digits(rows, 1 << WIDTH)


def row(relation, i):
    return (relation >> (WIDTH*i)) & ROW


def bit(relation, p, q):
    return (relation >> (WIDTH*p + q)) & 1


def transpose(relation):
    return sum(bit(relation, p, q) << (WIDTH*q + p)
               for p, q in product(range(WIDTH), repeat=2))


@cache
def product_mask(left, right):
    result = 0
    for i in range(WIDTH):
        active = row(left, i)
        value = 0
        while active:
            single = active & -active
            value |= row(right, single.bit_length()-1)
            active ^= single
        result |= value << (WIDTH*i)
    return result


def subset(lower, upper):
    return lower & upper == lower


def minimal_masks(values):
    result = []
    for value in sorted(set(values), key=lambda a: (a.bit_count(), a)):
        if not any(subset(other, value) for other in result):
            result.append(value)
    return sorted(result)


def selections(options, values):
    return [next(i for i, base in enumerate(options) if subset(base, v)) for v in values]


def close(start, actions):
    seen = set(start)
    queue = deque(seen)
    while queue:
        mask = queue.popleft()
        for action in actions:
            after = product_mask(mask, action)
            if after not in seen:
                seen.add(after)
                queue.append(after)
    return seen


def starts_word(direct, actions, letters):
    relation = direct
    for a in letters:
        relation = product_mask(relation, actions[a])
    return relation


def circle_witness(relation, delta):
    for left, right, branch in product(range(3), range(3), range(2)):
        colours = (left, right, branch)
        p = 3*left + colours.count(left) - 1
        q = 3*right + colours.count(right) - 1
        if colours.count(branch) != delta and bit(relation, q, p):
            return digits(colours, 3)
    raise ValueError('non-closing ordinary cycle')


def triangle_witness(word):
    choices = [(None,) if a == 0 else (2,) if a == 1 else (0, 1) for a in word]
    for outward in product(*choices):
        for links, ds in partial_triangle(outward):
            if all(a == 0 or d != (3 if a == 1 else a - 1) for a, d in zip(word, ds, strict=True)):
                return 1 + digits((*links, *(0 if x is None else x for x in outward)), 3)
    return 0


def local_witness(tag, incoming, outgoing):
    left, right = incoming//3, outgoing//3
    if tag < 5:
        options = (None,) if tag == 0 else (2,) if tag == 1 else (0, 1)
        for extra in options:
            hues = (left, right, extra)
            if hues.count(left) == incoming%3+1 or hues.count(right) != outgoing%3+1:
                continue
            if extra is not None and hues.count(extra) == (3 if tag == 1 else tag-1):
                continue
            return 1 + (0 if extra is None else extra+1)
    else:
        options = (None,) if tag == 5 else (0, 1)
        for extra in options:
            for links, (first, last, child) in partial_triangle((left, right, extra)):
                if first == incoming%3+1 or last != outgoing%3+1:
                    continue
                if extra is not None and child == tag-5:
                    continue
                return 1 + (0 if extra is None else extra+1) + 4*digits(links, 3)
    return 0


def hub_options():
    ordinary = [tuple(3*c + cs.count(c) - 1 for c in cs)
                for cs in product(range(3), repeat=3)]
    triangular = [tuple(3*c + d - 1 for c, d in row) for row in triangle_rows(3)]
    return ordinary, triangular


def select_hubs(relations, hubs):
    """Greedily cover legal ordered triples, using a repeatable sample to score hubs."""
    n = len(relations)
    # Rows list the compatible hub pairs per arm; columns list compatible arms per hub.
    support, compatible = [], []
    for position in range(3):
        rows = [sum(bit(r, x[position], y[position]) << i
                    for i, (x, y) in enumerate(hubs)) for r in relations]
        support.append(rows)
        compatible.append([sum(((row >> i) & 1) << a for a, row in enumerate(rows))
                           for i in range(len(hubs))])
    scores = [a.bit_count() * b.bit_count() * c.bit_count()
              for a, b, c in zip(*compatible, strict=True)]

    # Each slice fixes the first two arms. Its bits are the still uncovered
    # third arms, ordered to give the usual row-major traversal of triples.
    pairs = [(i, j) for i, j in product(range(n), repeat=2) if i or j]
    full = (1 << n) - 1
    remaining = [full if i and j else full ^ 1 for i, j in pairs]
    rng = Random(7811)
    chosen = []

    @cache
    def indices(mask):
        return tuple(i for i in range(n) if mask & (1 << i))

    while True:
        ends = list(accumulate(mask.bit_count() for mask in remaining))
        uncovered = ends[-1]
        if not uncovered:
            return chosen
        sample = range(uncovered) if uncovered <= 6000 else rng.sample(range(uncovered), 6000)
        # Count one hit for every common hub bit. Each bit position in a
        # plane belongs to one hub; the planes are its binary hit counter.
        planes = []
        for index in sample:
            slot = bisect_right(ends, index)
            i, j = pairs[slot]
            k = indices(remaining[slot])[index - (ends[slot - 1] if slot else 0)]
            carry = support[0][i] & support[1][j] & support[2][k]
            for level, old in enumerate(planes):
                if not carry:
                    break
                planes[level] = old ^ carry
                carry &= old
            if carry:
                planes.append(carry)
        weights = [sum(((plane >> h) & 1) << level for level, plane in enumerate(planes))
                   for h in range(len(hubs))]
        pick = max(range(len(hubs)), key=lambda h: (weights[h], scores[h]))
        assert weights[pick] > 0
        chosen.append(hubs[pick])
        first, second, third = (row[pick] for row in compatible)
        for s, (i, j) in enumerate(pairs):
            if (first >> i & 1) and (second >> j & 1):
                remaining[s] &= ~third


def smaller_pair_floor(pair_floor, third, rng):
    # A two-arm lower bound need only meet all legal third-arm supports.
    # Trim it to a transversal, then cover the original bounds by a smaller
    # list of these certified transversals.
    hints = set()
    for mask in pair_floor:
        bits = [1 << i for i in range(mask.bit_length()) if mask >> i & 1]
        for _ in range(20):
            rng.shuffle(bits)
            candidate = mask
            for bit in bits:
                reduced = candidate ^ bit
                if all(reduced & option for option in third):
                    candidate = reduced
            hints.add(candidate)
    boxes = [(mask, sum(1 << j for j, p in enumerate(pair_floor) if subset(mask, p)))
             for mask in sorted(hints)]
    uncovered = (1 << len(pair_floor)) - 1
    kept = []
    while uncovered:
        mask, box = max(boxes, key=lambda item: (item[1] & uncovered).bit_count())
        assert box & uncovered
        kept.append(mask)
        uncovered &= ~box
    return sorted(kept)


def theta_certificate(masks, hubs):
    # Position-specific subset witnesses shrink the Cartesian-product
    # certificate. The direct mask remains the first option at each position.
    support = [[sum(bit(r, x[p], y[p]) << i for i, (x, y) in enumerate(hubs)) for r in masks]
               for p in range(3)]
    small = [[row[0], *minimal_masks(row[1:])] for row in support]
    instructions = [selections(candidates[1:], family[1:]) for candidates, family in
                    zip(small, support, strict=True)]
    # For the first two ports distinguish whether the direct edge has already
    # been used. A pair can be replaced by any smaller simultaneous hub mask.
    pair_cases = []
    rng = Random(212612)
    for count in (0, 1):
        pair_masks = [x & y for i, x in enumerate(small[0]) for j, y in enumerate(small[1])
                      if int(i == 0) + int(j == 0) == count]
        pair_small = minimal_masks(pair_masks)
        third = small[2][count:]
        pair_small = smaller_pair_floor(pair_small, third, rng)
        choose = selections(pair_small, pair_masks)
        assert all(x & y for x, y in product(pair_small, third))
        pair_cases.append((pair_small, choose))
    assert all(support[0][i] & support[1][j] & support[2][k]
               for i, j, k in product(range(len(masks)), repeat=3)
               if (i == 0)+(j == 0)+(k == 0) <= 1)
    data = {'Hubs': [digits((*x, *y), 9) for x, y in hubs]}
    for p in range(3):
        data[f'Support{p}'] = support[p]
        data[f'Floor{p}'] = small[p]
        data[f'FloorIndex{p}'] = instructions[p]
    for cap, (floor, chosen) in enumerate(pair_cases):
        data[f'PairFloor{cap}'] = floor
        data[f'PairIndex{cap}'] = chosen
    return data


def generate():
    raw = [pack(generators()[s]) for s in SITES]
    actions = [transpose(m) for m in raw]
    edge = sum(1 << (9*p + q) for p, q in product(range(9), repeat=2)
               if p//3 == q//3 and p != q)
    site = []
    for name in SITES:
        art = []
        for a, b in product(range(3), repeat=2):
            for extra in ((None,) if name == 'B' else (2,) if name == 'R' else (0, 1)):
                cs = (a, b, extra)
                if extra is not None and cs.count(extra) == (3 if name == 'R' else int(name)):
                    continue
                art.append((3*a + cs.count(a)-1, 3*b + cs.count(b)-1))
        site.append(sum(1 << (9*p+q) for p, q in set(art)))
    for h, incoming, action in zip(site, raw, actions, strict=True):
        assert transpose(h) == h
        assert product_mask(edge, h) == incoming
        assert product_mask(h, edge) == action
    seed1 = [product_mask(edge, a) for a in actions]
    seed3 = [starts_word(edge, actions, w) for w in product(range(5), repeat=3)]
    short = minimal_masks(close(seed1, actions))
    long = minimal_masks(close(seed3, actions))
    assert (len(short), len(long)) == (123, 114)
    recorded = {
        'direct': [edge], 'site': site, 'incoming': raw, 'action': actions,
        'short': short, 'shortSeed': selections(short, seed1),
        'shortNext': selections(short, [product_mask(r, t) for r, t in product(short, actions)]),
        'long': long, 'longSeed': selections(long, seed3),
        'longNext': selections(long, [product_mask(r, t) for r, t in product(long, actions)]),
        'longCircle': [circle_witness(r, delta) for r, delta in product(long, (1, 2, 3))],
        'triangleCircle': [triangle_witness(w) for w in product(range(5), repeat=3)],
        'triangleIncoming': [pack(triangle_table(i)) for i in (None, 1, 2, 3)]
    }
    for w, model in zip(product(range(5), repeat=3), recorded['triangleCircle'], strict=True):
        if any(i >= 2 for i in w):
            assert bool(model) == any(i not in (0, 3) for i in w)
    for word, table in zip(((0, 0), (0, 4), (0, 0), (0,)), recorded['triangleIncoming'], strict=True):
        model = pack(tuple(1 << i for i in range(9)))
        for a in word:
            model = product_mask(model, raw[a])
        assert subset(model, table)
    all_steps = raw + recorded['triangleIncoming']
    recorded['tileStates'] = [local_witness(tag, p, q) for tag, p, q in
                              product(range(9), repeat=3)]
    for tag, p, q in product(range(9), repeat=3):
        assert bool(recorded['tileStates'][81*tag+9*p+q]) == bool(bit(all_steps[tag], p, q))
    recorded['tileSeed'] = selections(short, [product_mask(t, edge) for t in all_steps])
    recorded['tilePrepend'] = selections(short, [product_mask(t, r)
                                                  for t, r in product(all_steps, short)])
    recorded['longPrepend'] = selections(long, [product_mask(t, r)
                                                 for t, r in product(raw, long)])
    # Stable breadth-first discovery order is used only for the greedy
    # optimization. Certificate indices always refer to canonical numeric
    # order, irrespective of the heuristic's sample order.
    identity, old = relations()
    greedy_order = [pack(threshold(identity)),
                    *(pack(r) for r in minimal({threshold(t): s for t, s in old.items()}))]
    assert set(greedy_order[1:]) == set(short)
    ordinary, triangular = hub_options()
    for prefix, end in (('plain', ordinary), ('tri', triangular)):
        hubs = select_hubs(greedy_order, list(product(ordinary, end)))
        data = theta_certificate([edge, *short], hubs)
        if prefix == 'tri':
            colours = {tuple(3*c+d-1 for c, d in ports): links for ports, links in triangle_rows(3).items()}
            data['HubEdges'] = [digits(colours[y], 3) for _, y in hubs]
        recorded.update((prefix + suffix, value) for suffix, value in data.items())
        print(prefix, len(hubs), 'hub witnesses, slot families',
              [len(data[f'Floor{i}']) - 1 for i in range(3)],
              'pair families', [len(data[f'PairFloor{i}']) for i in range(2)], flush=True)
    return recorded


def unpack_digits(value, base, count):
    result = []
    for _ in range(count):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return tuple(result)


def validate_export(data):
    # Choose witnesses by the stored indices and decode colours directly
    # from the exported natural numbers.
    direct, = data['direct']
    assert all(bool(bit(direct, p, q)) == (p//3 == q//3 and p != q)
               for p, q in product(range(9), repeat=2))
    assert data['incoming'] == [pack(generators()[s]) for s in SITES]
    assert data['triangleIncoming'] == [pack(triangle_table(i)) for i in (None, 1, 2, 3)]
    for internal, incoming, action in zip(data['site'], data['incoming'], data['action'], strict=True):
        assert internal == transpose(internal)
        assert product_mask(direct, internal) == incoming and product_mask(internal, direct) == action
    short, long = data['short'], data['long']
    assert len(short) == 123 and len(long) == 114
    incoming = data['incoming'] + data['triangleIncoming']
    if 'tileStates' in data:
        for tag, p, q in product(range(9), repeat=3):
            witness = data['tileStates'][81*tag + 9*p + q]
            assert bool(witness) == bool(bit(incoming[tag], p, q))
            if not witness:
                continue
            packed, ext = divmod(witness-1, 4)
            other = ext-1 if ext else None
            assert (other is None) == (tag in (0, 5))
            if tag < 5:
                assert packed == 0
                hues = (p//3, q//3, other)
                assert hues.count(p//3) != p%3+1 and hues.count(q//3) == q%3+1
                if tag:
                    assert (other == 2) == (tag == 1)
                    assert hues.count(other) != (3 if tag == 1 else tag-1)
            else:
                links = unpack_digits(packed, 3, 3)
                outward = (p//3, q//3, other)
                rows = [(links[j-1], links[j], value) for j, value in enumerate(outward)]
                assert rows[0].count(outward[0]) != p%3+1 and rows[1].count(outward[1]) == q%3+1
                assert all(rows[j].count(h) != rows[(j+1)%3].count(h) for j, h in enumerate(links))
                if tag > 5:
                    assert other in (0, 1) and rows[2].count(other) != tag-5
    for j, site in enumerate(incoming):
        assert subset(short[data['tileSeed'][j]], product_mask(site, direct))
        for i, arm in enumerate(short):
            assert subset(short[data['tilePrepend'][123*j+i]], product_mask(site, arm))
    for j, (site, action) in enumerate(zip(data['incoming'], data['action'], strict=True)):
        assert transpose(site) == action
        assert subset(short[data['shortSeed'][j]], product_mask(direct, action))
        for i, arm in enumerate(short):
            assert subset(short[data['shortNext'][5*i+j]], product_mask(arm, action))
        for i, arm in enumerate(long):
            assert subset(long[data['longPrepend'][114*j+i]], product_mask(site, arm))
            assert subset(long[data['longNext'][5*i+j]], product_mask(arm, action))
    for j, (a, b, c) in enumerate(product(incoming[:5], repeat=3)):
        matrix = product_mask(a, product_mask(b, product_mask(c, direct)))
        assert subset(long[data['longSeed'][j]], matrix)
    for i, mask in enumerate(long):
        for extra in range(3):
            hues = unpack_digits(data['longCircle'][3*i+extra], 3, 3)
            a, b, s = hues
            assert s != 2 and hues.count(s)-1 != extra
            assert bit(mask, 3*b+hues.count(b)-1, 3*a+hues.count(a)-1)
    for letters, witness in zip(product(range(5), repeat=3), data['triangleCircle'], strict=True):
        if not witness:
            assert not any(a >= 2 for a in letters) or all(a in (0, 3) for a in letters)
            continue
        c0, c1, c2, *external = unpack_digits(witness-1, 3, 6)
        links = (c0, c1, c2)
        rows = [(links[v-1], links[v]) + ((col,) if art else ())
                for v, (art, col) in enumerate(zip(letters, external, strict=True))]
        for v, (art, col) in enumerate(zip(letters, external, strict=True)):
            if art == 1:
                assert col == 2 and rows[v].count(col) != 3
            elif art:
                assert col != 2 and rows[v].count(col) != art-1
            assert rows[v].count(links[v]) != rows[(v+1)%3].count(links[v])
    for prefix in ('plain', 'tri'):
        hubs = [unpack_digits(hub, 9, 6) for hub in data[prefix+'Hubs']]
        for k, entry in enumerate(hubs):
            for offset in (0, 3) if prefix == 'plain' else (0,):
                end = entry[offset:offset+3]
                colours = [p//3 for p in end]
                assert all(p%3+1 == colours.count(p//3) for p in end)
            if prefix == 'tri':
                ports = entry[3:]
                lnk = unpack_digits(data['triHubEdges'][k], 3, 3)
                sites = [(lnk[v-1], lnk[v], port//3) for v, port in enumerate(ports)]
                assert all(s.count(port//3) == port%3 + 1 for s, port in zip(sites, ports, strict=True))
                assert all(sites[v].count(c) != sites[(v+1)%3].count(c) for v, c in enumerate(lnk))
        floors = [data[f'{prefix}Floor{p}'] for p in range(3)]
        for p in range(3):
            support = data[f'{prefix}Support{p}']
            assert support[0] == floors[p][0]
            for i, arm in enumerate([direct, *short]):
                assert support[i] == sum(bit(arm, hub[p], hub[3+p]) << k for k, hub in enumerate(hubs))
                if i:
                    j = data[f'{prefix}FloorIndex{p}'][i-1]
                    assert subset(floors[p][1+j], support[i])
        for count in (0, 1):
            both = [a & b for i, a in enumerate(floors[0]) for j, b in enumerate(floors[1])
                    if int(i == 0) + int(j == 0) == count]
            floor = data[f'{prefix}PairFloor{count}']
            assert all(subset(floor[k], value) for k, value in
                       zip(data[f'{prefix}PairIndex{count}'], both, strict=True))
            assert all(a & b for a, b in product(floor, floors[2][count:]))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--json', type=Path)
    parser.add_argument('--lean', type=Path)
    parser.add_argument('--check-json', type=Path)
    args = parser.parse_args()
    data = json.loads(args.check_json.read_text()) if args.check_json else generate()
    validate_export(data)
    if args.json:
        args.json.write_text(json.dumps(data, separators=(',', ':')) + '\n')
    write_or_check('ArmData', render_arrays('ArmData', data, 12), args.lean)
    print('families', len(data['short']), len(data['long']), 'checked')
