"""Local port relations shared by the certificate generators.

Rows are bit sets of outgoing ports. A port has index 3*hue + degree - 1.
All candidate triangle colourings are checked on their three internal edges.
The Lean proof does not trust these programs. It checks the required
inclusions and individual witnesses from the definitions.
"""

from collections import deque
from functools import cache
from itertools import product

MISSING, RED = 'bare', 'red'


def transition(allowed, child_degree):
    """Point transition with an attached edge of a permitted hue and given far degree."""
    rows = [0] * 9
    for incoming, previous_degree in product(range(3), (1, 2, 3)):
        for outgoing, branch in product(range(3), allowed):
            local = (incoming, outgoing, branch)
            if local.count(incoming) == previous_degree or local.count(branch) == child_degree:
                continue
            rows[3*incoming + previous_degree - 1] |= 1 << (3*outgoing + local.count(outgoing) - 1)
    return tuple(rows)


def compose(left, right):
    """Compose Boolean relations represented as tuples of bit-set rows."""
    return tuple(or_rows(mask, right) for mask in left)


def or_rows(mask, rows):
    joined = 0
    while mask:
        selected = mask & -mask
        joined |= rows[selected.bit_length() - 1]
        mask ^= selected
    return joined


def closes(relation):
    return any(mask & (1 << i) for i, mask in enumerate(relation))


def bare_site():
    result = []
    for incoming, degree in product(range(3), (1, 2, 3)):
        row = 0
        for outgoing in range(3):
            local = (incoming, outgoing)
            if local.count(incoming) != degree:
                row |= 1 << (3*outgoing + local.count(outgoing) - 1)
        result.append(row)
    return tuple(result)


def partial_triangle(port_colours):
    """Yield internal edge hues and the resulting exterior counts of a triangle.

    Index cycle sites from the parent port. An absent port is a bare site.
    The third internal edge goes from site 2 back to the parent.
    """
    for links in product(range(3), repeat=3):
        rows = [(ports, links[v-1], links[v]) for v, ports in enumerate(port_colours)]
        if any(rows[v].count(c) == rows[(v+1) % 3].count(c) for v, c in enumerate(links)):
            continue
        yield links, tuple(row.count(c) for c, row in zip(port_colours, rows, strict=True))


@cache
def triangle_rows(arity):
    rows = {}
    for colours in product(range(3), repeat=arity):
        extended = (*colours, *(None for _ in range(3-arity)))
        for links, degrees in partial_triangle(extended):
            key = tuple(zip(colours, degrees))
            rows[key] = links
    return rows


def generators():
    return {'B': bare_site(), 'R': transition((2,), 3),
            **{str(i): transition((0, 1), i) for i in (1, 2, 3)}}


def relations():
    """Breadth-first enumeration in letter order, used to break greedy ties."""
    identity = tuple(1 << s for s in range(9))
    tables = generators()
    source = {table: label for label, table in tables.items()}
    queue = deque(source)
    while queue:
        rel = queue.popleft()
        for label, table in tables.items():
            ext = compose(rel, table)
            if ext not in source:
                source[ext] = source[rel] + label
                queue.append(ext)
    return identity, source


def threshold(rel):
    # The far end of the path must have the correct colour and a distinct count.
    return tuple(sum(1 << (3*c+d) for c, d in product(range(3), repeat=2)
                     if row & ((7 ^ (1 << d)) << (3*c))) for row in rel)


def subsumes(smaller, bigger):
    return all(a & b == a for a, b in zip(smaller, bigger, strict=True))


def minimal(options):
    """Choose the inclusion-minimal relations, keeping breadth-first order among ties."""
    kept = {}
    for relation, word in sorted(options.items(), key=lambda item: sum(r.bit_count() for r in item[0])):
        if not any(subsumes(other, relation) for other in kept):
            kept[relation] = word
    return kept


def triangle_table(delta):
    """Incoming transitions of a two-port triangle with a missing or binary third edge."""
    rows = [0] * 9
    allowed = (None,) if delta is None else (0, 1)
    for left, right, extra in product(range(3), range(3), allowed):
        for _, (first, last, other) in partial_triangle((left, right, extra)):
            if delta is not None and other == delta:
                continue
            for outside in (1, 2, 3):
                if outside != first:
                    rows[3*left + outside - 1] |= 1 << (3*right + last - 1)
    return tuple(rows)


@cache
def local_ports(kind, colours):
    if kind == 'point':
        return (tuple(colours.count(c) for c in colours),)
    return tuple({counts for _, counts in partial_triangle(colours)})


def child_ports(summary):
    if summary == MISSING:
        return ((None, 0),)
    if summary == RED:
        return ((2, 3),)
    return ((0, summary), (1, summary))


@cache
def node_cap(kind, left, right):
    left_ports, right_ports = (child_ports(child) for child in (left, right))
    admissible = [set(), set()]
    for colour, lport, rport in product((0, 1), left_ports, right_ports):
        local = (colour, lport[0], rport[0])
        for par, ldeg, rdeg in local_ports(kind, local):
            if lport[0] is not None and ldeg == lport[1]:
                continue
            if rport[0] is not None and rdeg == rport[1]:
                continue
            admissible[colour].add(par)
    assert admissible[0] and admissible[0] == admissible[1]
    if kind == 'triangle':
        # A fictitious leaf on the parent port forces a local count other
        # than one, for any values selected from the other two subtrees.
        choices = admissible[0] - {1}
        assert choices
        return min(choices)
    return min(admissible[0])
