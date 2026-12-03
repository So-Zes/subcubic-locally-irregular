"""Construct three-colourings and verify them on the original graph.

Run python3 scripts/check_construction.py. Only the standard library is needed.
The small census includes every labelled subcubic graph up to the given order.
For these graphs an independent exact cover by locally irregular edge sets also
tests decomposability. Further examples exercise each choice of root and compress
a supplied five-colour witness. A seeded sample includes cubic graphs, edge
deletions and subdivisions. Each rejection is independently checked.

The construction follows the paper. It uses local multiplicity tables computed
afresh, storing an edge-colouring for each attainable port state. It imports no
certificate data or generator code. The Lean proof does not trust this test.
"""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations, pairwise, product
from random import Random


def edge(u, v):
    return (u, v) if u < v else (v, u)


def graph_on(vertices, edges):
    graph = {v: set() for v in vertices}
    for u, v in edges:
        assert u != v and v not in graph[u]
        graph[u].add(v)
        graph[v].add(u)
    return graph


def edges_of(graph):
    return sorted((u, v) for u in graph for v in graph[u] if u < v)


def induced(graph, vertices):
    return {v: graph[v] & vertices for v in vertices}


def reachable(graph, root, omit=None):
    seen = {root}
    stack = [root]
    while stack:
        u = stack.pop()
        for v in graph[u] - seen:
            if edge(u, v) != omit:
                stack.append(v)
                seen.add(v)
    return seen


def components(graph):
    remaining = set(graph)
    while remaining:
        part = reachable(graph, min(remaining))
        yield part
        remaining -= part


def verify(graph, colours, palette=None):
    """Compare the two endpoint counts in the colour of every original edge."""
    assert set(colours) == set(edges_of(graph))
    counts = {v: Counter() for v in graph}
    for (u, v), hue in colours.items():
        assert palette is None or hue in range(palette)
        counts[u][hue] += 1
        counts[v][hue] += 1
    for (u, v), hue in colours.items():
        assert counts[u][hue] != counts[v][hue], (u, v, hue, counts[u], counts[v])


def decomposition_witness(graph):
    """Exact cover of a small edge set by locally irregular subgraphs of any size."""
    edges = edges_of(graph)
    irregular = set()
    for mask in range(1, 1 << len(edges)):
        part = [e for i, e in enumerate(edges) if mask >> i & 1]
        counts = Counter(v for pair in part for v in pair)
        if all(counts[u] != counts[v] for u, v in part):
            irregular.add(mask)

    @cache
    def cover(remaining):
        if not remaining:
            return ()
        first = remaining & -remaining
        part = remaining
        while part:
            if part & first and part in irregular:
                rest = cover(remaining ^ part)
                if rest is not None:
                    return (part, *rest)
            part = (part - 1) & remaining
        return None

    parts = cover((1 << len(edges)) - 1)
    if parts is None:
        return None
    return {e: hue for hue, part in enumerate(parts)
            for i, e in enumerate(edges) if part >> i & 1}


def cubic_shore(graph):
    """Find a bipartition with all vertices of one shore cubic, if it exists."""
    side = {next(iter(graph)): False}
    stack = list(side)
    while stack:
        u = stack.pop()
        for v in graph[u]:
            if v not in side:
                side[v] = not side[u]
                stack.append(v)
            elif side[v] == side[u]:
                return None
    for value in (False, True):
        shore = {v for v in side if side[v] == value}
        if shore and all(len(graph[v]) == 3 for v in shore):
            return shore
    return None


def colour_shore(graph, shore):
    """Drop one edge at each opposite vertex, then distinguish its two retained neighbours."""
    mates = {}

    def augment(u, visited):
        for v in sorted(graph[u] - visited):
            visited.add(v)
            if v not in mates or augment(mates[v], visited):
                mates[v] = u
                return True
        return False

    for u in sorted(shore):
        if not augment(u, set()):
            raise AssertionError('No distinct representatives for the cubic shore')
    conflicts = {u: set() for u in shore}
    for v in set(graph) - shore:
        keep = graph[v] - {mates.get(v, min(graph[v]))}
        if len(keep) == 2:
            u, w = keep
            conflicts[u].add(w)
            conflicts[w].add(u)
    labels = {}
    for u in sorted(shore):
        assert len(conflicts[u]) <= 2
        used = {labels[v] for v in conflicts[u] if v in labels}
        labels[u] = min(set(range(3)) - used)
    return {edge(u, v): labels[u] for u in shore for v in graph[u]}


def maximal_centres(graph):
    """Add original cubic vertices while preserving independence and connectivity."""
    centres = set()
    remaining = set(graph)
    # A rejected cut vertex either loses a neighbour to the centre set or
    # keeps a neighbour on each side of its cut. In both cases it stays ineligible.
    for v in sorted(graph):
        if len(graph[v]) != 3 or graph[v] & centres:
            continue
        rest = remaining - {v}
        if rest and reachable(induced(graph, rest), min(rest)) == rest:
            centres.add(v)
            remaining = rest
    return centres


class Cactus:
    """The bridge tree with the original singleton or cyclic order at each node."""

    def __init__(self, graph):
        bridges = [e for e in edges_of(graph) if e[1] not in reachable(graph, e[0], e)]
        core = {v: set(neighbours) for v, neighbours in graph.items()}
        for u, v in bridges:
            core[u].remove(v)
            core[v].remove(u)
        self.bags = []
        self.home = {}
        for part in components(core):
            root = min(part)
            order = [root]
            if len(part) > 1:
                assert all(len(core[v]) == 2 for v in part)
                v = min(core[root])
                while v != root:
                    previous = order[-1]
                    order.append(v)
                    v, = core[v] - {previous}
                assert set(order) == part and len(order) == len(part)
            self.home.update((v, len(self.bags)) for v in order)
            self.bags.append(order)
        self.tree = {b: {} for b in range(len(self.bags))}
        for u, v in bridges:
            a, b = self.home[u], self.home[v]
            assert a != b and b not in self.tree[a]
            self.tree[a][b] = self.tree[b][a] = (u, v)
        assert len(bridges) == len(self.bags) - 1


def compress_cactus(graph, cactus, witness):
    """Compress the star partitions on each cycle and shift labels across bridges."""
    verify(graph, witness)
    local = {v: {} for v in graph}
    for bag in cactus.bags:
        if len(bag) == 1:
            continue
        cycle = [edge(u, v) for u, v in pairwise(bag + bag[:1])]
        start = next((i for i, e in enumerate(cycle) if witness[cycle[i-1]] != witness[e]), 0)
        runs = []
        for e in cycle[start:] + cycle[:start]:
            if not runs or witness[e] != witness[runs[-1][0]]:
                runs.append([])
            runs[-1].append(e)
        last = None
        for i, run in enumerate(runs):
            forbidden = {last}
            if i == len(runs) - 1 and i > 0:
                forbidden.add(0)  # the first run received zero
            label = min(set(range(3)) - forbidden)
            for e in run:
                for v in e:
                    local[v][witness[e]] = label
            last = label
    for v in graph:
        for u in sorted(graph[v]):
            old = witness[edge(u, v)]
            if old not in local[v]:
                local[v][old] = min(set(range(3)) - set(local[v].values()))
    shifts = {0: 0}
    queue = [0]
    for a in queue:
        for b, (u, v) in cactus.tree[a].items():
            if b in shifts:
                continue
            if cactus.home[u] != a:
                u, v = v, u
            old = witness[edge(u, v)]
            shifts[b] = (shifts[a] + local[u][old] - local[v][old]) % 3
            queue.append(b)
    return {e: (local[e[0]][old] + shifts[cactus.home[e[0]]]) % 3
            for e, old in witness.items()}


def point_responses(ports, parent):
    """Enumerate the parent state after matching all far-end degrees at a singleton."""
    found = {}
    for choices in product(*ports.values()):
        hues = [hue for hue, _, _ in choices]
        if any(far is not None and hues.count(hue) == far for hue, far, _ in choices):
            continue
        colouring = {}
        output = None
        for e, (hue, _, child) in zip(ports, choices, strict=True):
            colouring.update(child)
            colouring[e] = hue
            if e == parent:
                output = hue, hues.count(hue)
        found[output] = colouring
    return found


def cycle_responses(cycle, ports, parent, cycle_hues):
    """Walk once around a cycle, matching the last state to the starting state."""
    exterior = {}
    for v in cycle:
        incident = [e for e in ports if v in e]
        assert len(incident) <= 1
        exterior[v] = incident[0] if incident else None
    found = {}
    for start in product(cycle_hues, (1, 2, 3)):
        # The second key records the response to the parent, wherever it lies on the cycle.
        states = {(start, None): {}}
        for u, v in pairwise(cycle + cycle[:1]):
            outside = exterior[u]
            options = ports[outside] if outside is not None else [(None, None, {})]
            following = {}
            for ((incoming, previous_count), parent_state), labels in states.items():
                for outgoing, (hue, far, child) in product(cycle_hues, options):
                    row = (incoming, outgoing, hue)
                    if row.count(incoming) == previous_count:
                        continue
                    if far is not None and row.count(hue) == far:
                        continue
                    response = parent_state
                    update = {edge(u, v): outgoing}
                    if outside is not None:
                        update[outside] = hue
                        if outside == parent:
                            response = hue, row.count(hue)
                    following[((outgoing, row.count(outgoing)), response)] = labels | child | update
            states = following
        for (last, response), labels in states.items():
            if last == start:
                found[response] = labels
    return found


def propagate(cactus, root, fixed, bridge_hues, cycle_hues):
    """Return one witness for each attainable parent state, then close the root."""
    def visit(b, previous):
        parent = None if previous is None else cactus.tree[b][previous]
        ports = {e: options for e, options in fixed.items() if any(v in e for v in cactus.bags[b])}
        if parent is not None:
            ports[parent] = [(hue, None, {}) for hue in bridge_hues(parent)]
        for a, e in cactus.tree[b].items():
            if a != previous:
                ports[e] = [(h, d, child) for (h, d), child in visit(a, b).items()]
        sites = cactus.bags[b]
        if len(sites) == 1:
            return point_responses(ports, parent)
        return cycle_responses(sites, ports, parent, cycle_hues)

    return visit(root, None).get(None)


def tree_path(tree, source, target):
    previous = {source: None}
    queue = [source]
    for u in queue:
        if u == target:
            break
        for v in tree[u]:
            if v not in previous:
                previous[v] = u
                queue.append(v)
    path = [target]
    while path[-1] != source:
        path.append(previous[path[-1]])
    return list(reversed(path))


def restore_centre(graph, centres, cactus, fixed):
    """Join three arms through their median bag; only arm bridges may also use red."""
    restored = min(centres)
    sites = sorted(graph[restored])
    homes = [cactus.home[v] for v in sites]
    assert len(set(homes)) == 3 and all(len(cactus.bags[b]) == 1 for b in homes)
    paths = [tree_path(cactus.tree, homes[0], target) for target in homes[1:]]
    median = homes[0]
    for a, b in zip(*paths):
        if a != b:
            break
        median = a
    assert homes.count(median) <= 1
    arms = {cactus.tree[a][b] for path in paths for a, b in pairwise(path)}
    category = 'three arms to triangle' if len(cactus.bags[median]) == 3 else 'three arms to star'
    for hues in product(range(3), repeat=3):
        for v, hue in zip(sites, hues, strict=True):
            fixed[edge(restored, v)] = [(hue, hues.count(hue), {})]
        labels = propagate(cactus, homes[0], fixed,
                           lambda e: range(3) if e in arms else range(2), range(3))
        if labels is not None:
            return category, labels
    raise AssertionError('Three arms failed to join')


def colour_component(graph, witness):
    """Apply the cubic-shore or cactus construction to one connected component."""
    if len(graph) == 1:
        return 'isolated vertex', {}
    shore = cubic_shore(graph)
    if shore is not None:
        return 'cubic shore', colour_shore(graph, shore)
    centres = maximal_centres(graph)
    cactus = Cactus(induced(graph, set(graph) - centres))
    if not centres:
        if witness is None:
            # A four-colour input for the compression step can also be found by
            # enumerating four-hue states on the bridge tree of the whole graph.
            witness = propagate(cactus, 0, {}, lambda _: range(4), range(4))
            if witness is None:
                return 'no four-colour witness', None
        return 'empty centre set', compress_cactus(graph, cactus, witness)

    fixed = {edge(u, v): [(2, 3, {})] for u in centres for v in graph[u]}
    if len(cactus.bags) == 1 and len(cactus.bags[0]) > 1:
        restored = min(centres)
        first, second, third = sorted(graph[restored])
        fixed[edge(restored, first)] = [(h, 1, {}) for h in range(2)]
        for v in (second, third):
            fixed[edge(restored, v)] = [(2, 2, {})]
        colours = propagate(cactus, 0, fixed, lambda _: range(2), range(2))
        assert colours is not None
        return 'pure cycle', colours
    for b, sites in enumerate(cactus.bags):
        if len(sites) > 1 and (len(sites) >= 4 or any(graph[v] & centres for v in sites)):
            colours = propagate(cactus, b, fixed, lambda _: range(2), range(3))
            assert colours is not None
            return 'eligible cycle root', colours
    return restore_centre(graph, centres, cactus, fixed)


def check_graph(graph, census, cases, supplied=None):
    assert all(len(neighbours) <= 3 for neighbours in graph.values())
    colours = {}
    for part in components(graph):
        connected = induced(graph, part)
        if supplied is not None:
            witness = {e: supplied[e] for e in edges_of(connected)}
        else:
            witness = decomposition_witness(connected) if census else None
        kind, labels = colour_component(connected, witness)
        cases[kind] += 1
        if census:
            assert (witness is None) == (labels is None)
        if labels is None:
            assert supplied is None
            if not census:
                if all(len(row) <= 2 for row in connected.values()):
                    # The only nonempty, connected, locally irregular graph
                    # of maximum degree two is a path of two edges.
                    assert len(edges_of(connected)) % 2 == 1
                else:
                    assert decomposition_witness(connected) is None
            colours = None
        else:
            verify(connected, labels, 3)
            if colours is not None:
                colours.update(labels)
    if colours is None:
        return False
    verify(graph, colours, 3)
    return True


def small_graphs(max_order):
    for n in range(max_order + 1):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            graph = graph_on(range(n), [e for i, e in enumerate(possible) if mask >> i & 1])
            if all(len(neighbours) <= 3 for neighbours in graph.values()):
                yield graph


def examples():
    # Move one spoke to a binary pendant cycle through all four residues of the length.
    for n in range(3, 13):
        cycle = [(i, i+1) for i in range(1, n)] + [(n, 1)]
        yield graph_on(range(n+1), cycle + [(0, i) for i in (1, 2, n)])
    # A long cycle with a bridge and three fixed red spokes.
    yield graph_on(range(7), [(1, 2), (2, 3), (3, 4), (4, 1), (4, 5), (5, 6),
                              (0, 1), (0, 2), (0, 3)])
    # Marked paths with a singleton median, then a triangle median and a two-port triangle.
    yield graph_on(range(5), [(0, 1), (0, 2), (2, 1), (0, 3), (3, 4), (4, 1)])
    yield graph_on(range(10), [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 7),
                               (7, 8), (8, 9), (9, 7), (8, 6), (4, 5), (5, 6), (6, 4)])
    yield graph_on(range(6), product(range(3), range(3, 6)))


def five_colour_example():
    """Two four-cycles joined by a two-edge path, split into five monochromatic paths."""
    paths = [(0, 1, 2), (2, 3, 0), (4, 5, 6), (6, 7, 4), (0, 8, 4)]
    witness = {edge(u, v): colour for colour, path in enumerate(paths) for u, v in pairwise(path)}
    graph = graph_on(range(9), witness)
    verify(graph, witness, 5)
    return graph, witness


def random_graphs(count, rng):
    for index in range(count):
        n = 2 * rng.randint(3, 11)
        cycle = [edge(i, (i+1) % n) for i in range(n)]
        order = list(range(n))
        existing = set(cycle)
        while True:
            rng.shuffle(order)
            matching = [edge(u, v) for u, v in zip(order[::2], order[1::2], strict=True)]
            if existing.isdisjoint(matching):
                break
        edges = cycle + matching
        if index % 3 == 1:
            edges = [e for e in edges if rng.random() < 0.65]
        if index % 3 == 2:
            subdivided = []
            for u, v in edges:
                chain = [u]
                for _ in range(rng.randrange(4)):
                    chain.append(n)
                    n += 1
                chain.append(v)
                subdivided.extend(pairwise(chain))
            edges = subdivided
        yield graph_on(range(n), edges)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--small-order', type=int, default=5, choices=range(0, 7))
    parser.add_argument('--samples', type=int, default=120)
    parser.add_argument('--seed', type=int, default=943764)
    args = parser.parse_args()
    if not __debug__:
        parser.error('Run the test with Python assertions enabled')
    if args.samples < 0:
        parser.error('--samples must be nonnegative')
    cases = Counter()
    for name, graphs, census in [('labelled census', small_graphs(args.small_order), True),
                                 ('fixed examples', examples(), False),
                                 ('random sample', random_graphs(args.samples, Random(args.seed)), False)]:
        total = coloured = 0
        for graph in graphs:
            coloured += check_graph(graph, census, cases)
            total += 1
        print(f'{name}: {coloured} of {total} graphs coloured and checked')
    graph, witness = five_colour_example()
    if not check_graph(graph, False, cases, witness):
        raise AssertionError('The supplied five-colour input could not be compressed')
    print('supplied five-colour input compressed to three colours and checked')
    for kind, count in sorted(cases.items()):
        print(f'  {kind}: {count} components')


if __name__ == '__main__':
    main()
