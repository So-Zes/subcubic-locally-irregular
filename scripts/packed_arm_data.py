"""Pack the exact integer tables from ArmData.lean into small lookup arrays.

Run python3 scripts/packed_arm_data.py to compare ArmPacked.lean, or use
--source FILE and --lean FILE to pack a freshly generated ArmData.lean.
The Lean proof does not trust this generator.
Each word stores consecutive entries, least significant entry first. A word
has at most 768 bits. Every entry is decoded and checked before the Lean file
is written.
"""

from argparse import ArgumentParser
from pathlib import Path
import re

from certificate_format import CERTIFICATES, doc, footer, header, write_or_check


DEFAULT_DATA = CERTIFICATES / 'ArmData.lean'


def read_tables(path):
    text = path.read_text()
    pattern = r'def (\w+) : Array Nat := #\[\s*([\d,\s]*)\]'
    matches = re.findall(pattern, text)
    assert len(matches) == len(re.findall(r'^def ', text, re.MULTILINE))
    return {name: [int(d) for d in re.findall(r'\d+', raw)] for name, raw in matches}


def pack_table(entries):
    width = max(1, max(entries, default=0).bit_length())
    per_word = max(1, 768 // width)
    words = [sum(value << (slot * width) for slot, value in enumerate(entries[start:start + per_word]))
             for start in range(0, len(entries), per_word)]
    mask = (1 << width) - 1
    assert all((words[i // per_word] >> (width * (i % per_word))) & mask == value
               for i, value in enumerate(entries))
    return width, per_word, words


def render(tables):
    lines = header('ArmPacked') + [
        '/-- Consecutive entries occupy fixed-width fields, starting with the low bits. -/',
        'structure Table where',
        '  size : Nat',
        '  width : Nat',
        '  perWord : Nat',
        '  words : Array Nat', '',
        'instance : GetElem Table Nat Nat (fun t i => i < t.size) where',
        '  getElem t i _ :=',
        '    (t.words[i / t.perWord]! >>> (t.width * (i % t.perWord))) &&& ((1 <<< t.width) - 1)', '',
    ]
    word_count = 0
    for name, values in tables.items():
        width, per_word, words = pack_table(values)
        lines.append(doc(name))
        lines.append(f'def {name} : Table := ⟨{len(values)}, {width}, {per_word}, #[')
        lines.append('  ' + ',\n  '.join(map(str, words)) + ']⟩')
        lines.append('')
        word_count += len(words)
    lines += footer('ArmPacked')
    return '\n'.join(lines), word_count


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--source', type=Path, default=DEFAULT_DATA)
    ap.add_argument('--lean', type=Path)
    args = ap.parse_args()
    tables = read_tables(args.source)
    result, words = render(tables)
    write_or_check('ArmPacked', result, args.lean)
    print(f'{len(tables)} tables, {sum(map(len, tables.values()))} verified entries, {words} words')


if __name__ == '__main__':
    main()
