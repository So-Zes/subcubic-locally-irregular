"""Render documented Lean data modules and compare or write their exact bytes.

With no output path a generator verifies the corresponding committed file.
All four generators use the same integer formatting and namespace conventions.
"""

from pathlib import Path
from textwrap import fill


CERTIFICATES = Path(__file__).resolve().parents[1] / 'SubcubicLocallyIrregular' / 'Certificates'

MODULES = {
    'ArmData': ('ArmCertificate', """/-!
# Relations for cycles and three arms

Each relation records possible pairs of end ports in nine rows of nine bits. The tables give
representatives for words of arbitrary length, extensions by one tile, and simultaneous states
at the two ends of three arms. See Section 6 of the paper.
-/"""),
    'ArmPacked': ('ArmPacked', """/-!
# Packed relations for cycles and three arms

Pack the entries of the arm certificate in fixed-width fields. The cycle and three-arm proofs
extract individual entries and verify their mathematical properties. See Section 6 of the paper.
-/"""),
    'CapData': ('CapCertificate', """/-!
# Responses of two closed branches

Each pair of child constraints at a point or triangle supplies a common parent count in both
ordinary colours. The tables record the count, the joining ports and the interior colours of the
triangle. See Section 6 of the paper.
-/"""),
    'CycleBases': ('CycleCertificate', """/-!
# Short chains and binary cycles

The one-site and two-site relations seed the calculation for ordinary cycles. Four repeating
binary relations and their closing ports handle a cycle with one pendant edge. See Section 6 of
the paper.
-/"""),
}

DESCRIPTIONS = {
    'direct': 'The single-edge relation linking equal hues at distinct multiplicities.',
    'site': 'The two-port relations at the five kinds of ordinary site.',
    'incoming': 'An incoming edge followed by an ordinary site, for each of the five kinds of site.',
    'action': 'An ordinary site followed by an outgoing edge, for each of the five kinds of site.',
    'short': 'The 123 representative end relations for nonempty arms.',
    'shortSeed': 'A representative contained in each one-site arm relation.',
    'shortNext': 'A representative after appending one ordinary site to a nonempty arm.',
    'long': 'The 114 representative end relations for chains of at least three ordinary sites.',
    'longSeed': 'A representative for each ordered triple of ordinary sites.',
    'longNext': (
        'A representative after appending one ordinary site to a chain of length at least '
        'three.'
    ),
    'longCircle': (
        'Two cycle hues and a spoke hue closing each long representative at each binary '
        'demand.'
    ),
    'triangleCircle': 'Interior and exterior hues for closing a triangle, indexed by its three sites.',
    'triangleIncoming': 'Incoming-edge relations at a triangle with its third incidence absent or binary.',
    'tileStates': 'Local hue witnesses for the incoming and outgoing ports of each tile.',
    'tileSeed': 'A representative contained in each one-tile arm relation.',
    'tilePrepend': 'A representative after placing a tile before a nonempty arm.',
    'longPrepend': (
        'A representative after placing an ordinary site before a chain of length at least '
        'three.'
    ),
    'triHubEdges': (
        'Three internal edge hues for the triangular endpoint of each recorded junction '
        'state.'
    ),
    'degree': (
        'The common parent count minus one for the two ordinary hues, indexed by node and '
        'child constraints.'
    ),
    'states': (
        'The two local child ports and their two remote partners for each parent hue and '
        'pair of constraints.'
    ),
    'triangleEdges': (
        'Internal edge hues of each triangle realizing the chosen response to its two '
        'children.'
    ),
    'oneSite': 'End relations for one ordinary site between two external incidences.',
    'twoSites': (
        'End relations for an ordered pair of ordinary sites between two external '
        'incidences.'
    ),
    'binaryIncoming': (
        'The relation for an incoming edge of an ordinary hue followed by a bare site in '
        'the two-colour chain.'
    ),
    'binaryPowers': (
        'The direct-edge relation in two hues and four consecutive powers obtained by '
        'adding bare sites.'
    ),
    'binaryEnds': 'A pair of closing ports for each of the four repeating binary chain relations.',
}

for prefix, end in [('plain', 'star'), ('tri', 'triangle')]:
    DESCRIPTIONS[prefix + 'Hubs'] = (
        f'Pairs of simultaneous three-port states at the initial star and terminal {end}.')
    for position in range(3):
        DESCRIPTIONS[f'{prefix}Support{position}'] = (
            f'For each arm relation, the junction states compatible at position {position} '
            f'of the star-to-{end} configuration.')
        DESCRIPTIONS[f'{prefix}Floor{position}'] = (
            f'The direct-edge support and the minimal nonempty-arm supports at position '
            f'{position} for a terminal {end}.')
        DESCRIPTIONS[f'{prefix}FloorIndex{position}'] = (
            f'For each nonempty arm, an index of a contained minimal support at position '
            f'{position} for a terminal {end}.')
    for used, description in [(0, 'no direct edge'), (1, 'one direct edge')]:
        DESCRIPTIONS[f'{prefix}PairFloor{used}'] = (
            'Sets of junction states covering the legal third-arm supports when the first '
            f'two arms contain {description} and the endpoint is a {end}.')
        DESCRIPTIONS[f'{prefix}PairIndex{used}'] = (
            f'For each pair of supports with {description}, a set of simultaneous states '
            f'contained in both supports for a terminal {end}.')


def header(module):
    namespace, overview = MODULES[module]
    return ['import Mathlib', '', overview, '', f'namespace SubcubicLocallyIrregular.{namespace}', '']


def footer(module):
    namespace, _ = MODULES[module]
    return [f'end SubcubicLocallyIrregular.{namespace}', '']


def doc(name):
    return fill('/-- ' + DESCRIPTIONS[name] + ' -/', width=98, break_long_words=False)


def render_arrays(module, tables, columns):
    lines = header(module)
    for name, values in tables.items():
        chunks = [', '.join(map(str, values[i:i+columns])) for i in range(0, len(values), columns)]
        lines.extend([doc(name), f'def {name} : Array Nat := #[', '  ' + ',\n  '.join(chunks) + ']', ''])
    return '\n'.join(lines + footer(module))


def write_or_check(module, data, path):
    encoded = data.encode('utf-8')
    if path is not None:
        path.write_bytes(encoded)
        return
    if encoded != (CERTIFICATES / (module + '.lean')).read_bytes():
        raise SystemExit(f'{module}.lean differs from the regenerated file')
    print(f'{module}.lean reproduced byte for byte')
