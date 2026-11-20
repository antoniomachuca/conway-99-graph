"""Level-wise symmetry-folded tree over the six S1 groups between the three K pairs of r07.
Stage for a canonical positive set P (level k): comb over group k; child P+{v} folds onto the
canonical level-(k+1) rep; the all-negative leaf is refuted by DRAT (S1 at-least-one).
Level-6 reps: bk0 (stage B), bk1/bk2 (DRAT on disk), others need new DRAT."""
import sys, json
sys.path.insert(0, '.')
from symmodel import *
G = [s1_group(0, 22, 23), s1_group(1, 22, 23), s1_group(0, 36, 37), s1_group(1, 36, 37),
     s1_group(22, 36, 37), s1_group(23, 36, 37)]
S = stab()
cn = lambda l: min(l, flipLit(l))
def img(p, s): return frozenset(cn(mapLit(p, l)) for l in s)
BK = {'bk0': [46, 74, 129, 157, 3769, 3854], 'bk1': [46, 74, 129, 157, 3769, 3857],
      'bk2': [46, 74, 129, 157, 3774, 3857]}
fullrep = {}
for name, b in BK.items():
    for p in S:
        fullrep.setdefault(img(p, frozenset(b)), (name, b))

def ordered(P):  # keep group order for readable cubes
    return [v for g in G for v in g if v in P]

levels = [[[]]]  # canonical reps per level, as ordered lists
stages = []      # (level, P, children: list of (v, target, perm))
for k in range(6):
    reps = []
    keyset = {}
    for P in levels[k]:
        ch = []
        for v in G[k]:
            c = frozenset(P) | {v}
            tgt = None
            if k == 5 and c in fullrep:
                tgt = fullrep[c][1]
            else:
                for r in reps:
                    if any(img(p, frozenset(r)) == c for p in S):
                        tgt = r; break
                if tgt is None:
                    if k == 5:
                        # new full rep: prefer the bk name if any
                        pass
                    tgt = ordered(c); reps.append(tgt)
            perm = next(p for p in S if foldOK2(p, P + [-x for x in G[k][:G[k].index(v)]] + [v], tgt))
            ch.append((v, tgt, perm))
        stages.append((k, P, ch))
    levels.append(reps)
for k, L in enumerate(levels):
    print('level', k, 'reps', len(L))
newfull = [r for r in levels[6] if frozenset(r) not in fullrep]
print('level-6 targets not bk*:', len(newfull))
json.dump({'groups': G, 'stages': [[k, P, [[v, t, p] for v, t, p in ch]] for k, P, ch in stages],
           'levels': levels, 'newfull': newfull}, open('bk_tree.json', 'w'))
print('stages', len(stages), 'negative DRAT leaves', len(stages))
