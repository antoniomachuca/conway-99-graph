"""Find which constraint groups of the 854 codeword system (codes854_milp.py) are needed for
infeasibility.  Probe (EXPLORED).  Usage: python3 -I core854.py SPEC [TIME]
SPEC: comma list of groups among C1, C4, BAL, and BAL filters like
  BAL:pi=e      (only rows with position pi = e at s)
  BAL:lam=F     (only rows whose letter at s'' has position F)
  BAL:s=1       (only rows with s = 1), BAL:s2=2, BAL:pair=1-2 (ordered pair s, s'')
"""
import itertools
import sys
import time

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

P = list(range(2, 14))
edge = lambda z: z // 2
sg = lambda z: 1 if z % 2 == 0 else -1
tw = lambda z: z ^ 1
NT = [frozenset((a, b)) for a, b in itertools.combinations(P, 2) if edge(a) != edge(b)]
base = lambda pr: frozenset(edge(z) for z in pr)
Y = frozenset(range(1, 7))
reps = [tuple(sorted(pr)) for pr in NT if min(pr) % 2 == 0]
tflip = lambda pr: frozenset(tw(z) for z in pr)


def codeword(y, A, B):
    w = {}
    for z in y:
        w[edge(z)] = ("e", sg(z))
    for z in A:
        w[edge(z)] = ("F", sg(z))
    for z in tflip(B):
        w[edge(z)] = ("P", sg(z))
    return w


def options():
    opts = []
    for oi, y in enumerate(reps):
        rest = sorted(Y - base(y))
        for f in itertools.combinations(rest, 2):
            f = frozenset(f)
            g = frozenset(rest) - f
            for A in [pr for pr in NT if base(pr) == f]:
                for B in [pr for pr in NT if base(pr) == g]:
                    opts.append((oi, frozenset(y), A, B))
    return opts


def build(opts, spec):
    words = [(codeword(y, A, B), codeword(tflip(y), B, A)) for (oi, y, A, B) in opts]
    rows = []
    for oi in range(30):
        rows.append(({i: 1 for i, o in enumerate(opts) if o[0] == oi}, 1, 1))
    if "C1" in spec:
        for pr in NT:
            rows.append(({i: 1 for i, o in enumerate(opts) if o[2] == pr or o[3] == pr}, 1, 1))
    if "C4" in spec:
        for z, x in itertools.combinations(P, 2):
            if edge(z) == edge(x):
                continue
            c = {}
            for i, (oi, y, A, B) in enumerate(opts):
                v = int(z in A and x in B) + int(z in B and x in A)
                if v:
                    c[i] = v
            rows.append((c, 2, 2))
    if "M1" in spec:
        # #{y in W : z in y, x in Phi(y)} = 2 for points z, x in different edges
        for z, x in itertools.permutations(P, 2):
            if edge(z) == edge(x):
                continue
            c = {}
            for i, (oi, y, A, B) in enumerate(opts):
                v = int(z in y and x in A) + int(z in tflip(y) and x in B)
                if v:
                    c[i] = v
            rows.append((c, 2, 2))
    bal = [s for s in spec if s.startswith("BAL")]
    if bal:
        filt = {}
        for b in bal:
            if ":" in b:
                for kv in b.split(":")[1:]:
                    k, v = kv.split("=")
                    filt.setdefault(k, set()).add(v)
        for s, s2 in itertools.permutations(sorted(Y), 2):
            if "s" in filt and str(s) not in filt["s"]:
                continue
            if "s2" in filt and str(s2) not in filt["s2"]:
                continue
            if "pair" in filt and f"{s}-{s2}" not in filt["pair"]:
                continue
            for lam in [(pp, g) for pp in "eFP" for g in (1, -1)]:
                if "lam" in filt and lam[0] not in filt["lam"]:
                    continue
                for pi in "eFP":
                    if "pi" in filt and pi not in filt["pi"]:
                        continue
                    c = {}
                    for i, ws in enumerate(words):
                        for w in ws:
                            if w[s2] == lam and w[s][0] == pi:
                                c[i] = c.get(i, 0) + w[s][1]
                    c = {i: v for i, v in c.items() if v}
                    if c:
                        rows.append((c, 0, 0))
    return rows


def solve(opts, rows, tl, integral=True):
    n = len(opts)
    M = lil_matrix((len(rows), n))
    for r, (c, l, h) in enumerate(rows):
        for i, v in c.items():
            M[r, i] = v
    res = milp(c=np.zeros(n), constraints=LinearConstraint(M.tocsr(), [r[1] for r in rows],
                                                          [r[2] for r in rows]),
               integrality=np.ones(n) if integral else np.zeros(n), bounds=Bounds(0, 1),
               options={"time_limit": tl, "disp": False})
    return res


if __name__ == "__main__":
    spec = sys.argv[1].split(",")
    tl = float(sys.argv[2]) if len(sys.argv) > 2 else 200
    opts = options()
    rows = build(opts, spec)
    t0 = time.time()
    res = solve(opts, rows, tl)
    print(f"{sys.argv[1]}: rows {len(rows)} -> status {res.status} ({res.message.split('(')[0].strip()}) "
          f"{time.time() - t0:.1f}s")
