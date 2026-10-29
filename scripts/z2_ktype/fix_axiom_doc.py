"""Rewrite the 'PROVED (choice-free) …' phrase in each theorem docstring from a lean log.

usage: fix_axiom_doc.py FILE.lean LOG   (only theorems whose axioms are a subset of
[propext, Quot.sound] are touched; anything else is reported and left alone)."""
import re, sys
src, log = sys.argv[1], sys.argv[2]
ax = {}
for line in open(log):
    m = re.search(r"'([\w.]+)' depends on axioms: \[(.*)\]", line)
    if m:
        ax[m.group(1).split('.')[-1]] = [a.strip() for a in m.group(2).split(',')]
    m = re.search(r"'([\w.]+)' does not depend on any axioms", line)
    if m:
        ax[m.group(1).split('.')[-1]] = []
s = open(src).read()
pat = re.compile(r"(/--(?:(?!-/).)*?)PROVED \(choice-free\)(?:, (?:no axioms|axioms \[[^\]]*\]))?\.((?:(?!-/).)*?-/\s*\ntheorem (\w+))", re.S)
bad = []
def sub(m):
    name = m.group(3)
    if name not in ax:
        bad.append(name + ': no axioms line'); return m.group(0)
    a = ax[name]
    if not set(a) <= {'propext', 'Quot.sound'}:
        bad.append(f'{name}: {a}'); return m.group(0)
    phrase = 'no axioms' if not a else 'axioms [' + ', '.join(a) + ']'
    return m.group(1) + 'PROVED (choice-free), ' + phrase + '.' + m.group(2)
s2 = pat.sub(sub, s)
open(src, 'w').write(s2)
print('theorems in log:', len(ax), 'problems:', bad)
