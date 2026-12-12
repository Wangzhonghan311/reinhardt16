#!/usr/bin/env python3
"""Check the identity, theorem names and complete axiom list of the supplied export.

The kernels check the proof terms. This small reader is only a guard against
replaying a different file, a partial export or an empty set of declarations.
"""
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
AXIOMS = {'Classical.choice', 'Quot.sound', 'propext'}


def check(ok, why):
    if not ok:
        raise ValueError(why)


def inspect(p):
    targets = (HERE / 'targets.txt').read_text().split()
    check(len(set(targets)) == len(targets) == 11, 'target list')
    expected = (HERE / 'export.sha256').read_text().split()[0]
    names = {0: ()}
    axioms, found = [], set()
    digest = sha256()
    with p.open('rb') as f:
        for line, raw in enumerate(f, 1):
            digest.update(raw)
            if line == 1:
                meta = json.loads(raw)['meta']
                check(meta['lean']['version'] == '4.37.0-rc2', 'toolchain')
                print('Lean', meta['lean']['version'], meta['lean']['githash'])
            # Top-level keys here are those of the pinned leanexport format.
            if raw.startswith(b'{"in":'):
                r = json.loads(raw)
                k = r['in']
                check(k not in names, 'duplicate name index')
                part = r['str'] if 'str' in r else r['num']
                names[k] = names[part['pre']] + (part.get('str', part.get('i')),)
            elif raw.startswith(b'{"axiom":'):
                a = json.loads(raw)['axiom']
                n = '.'.join(names[a['name']])
                check(not a['isUnsafe'] and n in AXIOMS, 'unexpected axiom ' + n)
                axioms.append(n)
            elif raw.startswith(b'{"thm":'):
                t = json.loads(raw)['thm']
                n = names[t['name']]
                if len(n) == 2 and n[0] == 'A16':
                    name = '.'.join(map(str, n))
                    if name in targets:
                        check(name not in found and 'value' in t, 'theorem ' + name)
                        found.add(name)
    check(digest.hexdigest() == expected, 'uncompressed export SHA-256')
    check(sorted(axioms) == sorted(AXIOMS), 'axiom inventory')
    check(found == set(targets), 'target inventory')
    print('Uncompressed SHA-256', digest.hexdigest())
    print('Export rows', line)
    print('Theorem declarations', ', '.join(targets))
    print('All axiom declarations', ', '.join(sorted(axioms)))


if __name__ == '__main__':
    inspect(Path(sys.argv[1]))
