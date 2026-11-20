#!/usr/bin/env python3
"""Symmetry-folded cube trees for a v2 K-type (2026-11-20; generalizes scripts/r07_sym/bk_tree.py).

State file <type>.json holds the group sequence, the canonical reps (signed cubes) per level,
the stages and the triage results.  A rep is killed either by a DRAT leaf (pre = rep, tree drat)
or by a stage: one group G_k split under the rep; every child folds (relabelling in Stab(g),
checked again in Lean by `foldOK`) onto a canonical rep of level k + 1; the all-negative child of
an S1 group folds onto a level k + 1 rep as well.

Commands:
  init  <r> <ngroups>          group sequence, level-0 rep []
  expand <r> <level>           expand every 'hard' rep of <level> (or 'new' if --force)
  jobs  <r> <level> <out.json> triage jobs: new reps of <level> + negative leaves of stages
  results <r> <log>            import run log lines {'leaf_id','ok'}
  stat  <r>
"""
import sys, json, itertools, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from symmodel import NEP, PIDX, REP, ORB, FLIP, xvar, rho, permOK, tw, mapLit, flipLit  # noqa

KT = {4: [0, 1, 6], 5: [0, 6, 11], 6: [0, 6, 15], 7: [0, 11, 18]}


def ep(c):
    a, b = NEP[REP[2 * c]]
    return (a // 2, b // 2)


def gvec(r):
    return [c in KT[r] for c in range(21)]


def fixG(p, g):
    return all(g[c] == g[ORB[rho(p, REP[2 * c])] // 2] for c in range(21))


def stab(g):
    out = []
    for perm in itertools.permutations(range(7)):
        for fl in range(128):
            p = [0] * 14
            for e in range(7):
                f = (fl >> e) & 1
                p[2 * e] = 2 * perm[e] + f
                p[2 * e + 1] = 2 * perm[e] + 1 - f
            if fixG(p, g):
                out.append(p)
    return out


def cn(v):
    return min(v, flipLit(v))


def clit(l):
    return cn(l) if l > 0 else -cn(-l)


def s1_group(o_row, c):
    u = REP[o_row]
    lo, hi = 2 * c, 2 * c + 1
    return [xvar(u, REP[lo]), xvar(u, FLIP[REP[lo]]), xvar(u, REP[hi]), xvar(u, FLIP[REP[hi]])]


def disjoint(e1, e2):
    return not set(e1) & set(e2)


def group_sequence(r, ngroups):
    """K-K S1 groups first, then greedy non-K orbits x (most K pairs disjoint from x's edge-pair),
    each giving its S1 groups to those K pairs and two binary pair variables to every earlier x."""
    K = KT[r]
    seq = []
    for c in K:
        for d in K:
            if c < d and disjoint(ep(c), ep(d)):
                seq += [("s1", s1_group(2 * c, d)), ("s1", s1_group(2 * c + 1, d))]
    chosen = []
    kor = {o for c in K for o in (2 * c, 2 * c + 1)}
    while len(seq) < ngroups:
        best = None
        for o in range(42):
            if o in kor or o in chosen:
                continue
            e = ep(o // 2)
            n = sum(disjoint(e, ep(c)) for c in K)
            # tie-break: orbits over edge-pairs touching earlier chosen ones
            t = sum(not disjoint(e, ep(x // 2)) for x in chosen)
            key = (n, t, -o)
            if best is None or key > best[0]:
                best = (key, o)
        o = best[1]
        for c in K:
            if disjoint(ep(o // 2), ep(c)):
                seq.append(("s1", s1_group(o, c)))
        for x in chosen:
            u = REP[o]
            seq.append(("bin", [xvar(u, REP[x])]))
            seq.append(("bin", [xvar(u, FLIP[REP[x]])]))
        chosen.append(o)
    return seq[:ngroups], chosen


class Act:
    """Action of Stab(g) on canonical variables, vectorized."""

    def __init__(self, S):
        self.S = S
        self.cache = {}
        self.P = np.array(S, dtype=np.int64)

    def col(self, v):
        if v not in self.cache:
            self.cache[v] = np.array([cn(mapLit(p, v)) for p in self.S], dtype=np.int64)
        return self.cache[v]

    def images(self, cube):
        cols = [self.col(abs(l)) * (1 if l > 0 else -1) for l in cube]
        if not cols:
            return np.zeros((len(self.S), 0), dtype=np.int64)
        M = np.stack(cols, axis=1)
        M.sort(axis=1)
        return M

    def key(self, cube):
        M = self.images(cube)
        if M.shape[1] == 0:
            return (), 0
        idx = np.lexsort(M.T[::-1])
        return tuple(int(x) for x in M[idx[0]]), int(idx[0])


def compose(a, b):  # (a ∘ b)[i] = a[b[i]]
    return [a[b[i]] for i in range(14)]


def inverse(a):
    inv = [0] * 14
    for i, x in enumerate(a):
        inv[x] = i
    return inv


def foldOK(p, src, tgt, g):
    s = {clit(l) for l in src}
    return permOK(p) and fixG(p, g) and all(clit(mapLit(p, l)) in s for l in tgt)


def load(r):
    return json.load(open(os.path.join(HERE, f"r{r:02d}.json")))


def save(r, st):
    p = os.path.join(HERE, f"r{r:02d}.json")
    json.dump(st, open(p + ".tmp", "w"))
    os.replace(p + ".tmp", p)


def cmd_init(r, ngroups):
    seq, chosen = group_sequence(r, ngroups)
    st = {"r": r, "K": KT[r], "groups": seq, "xorbits": chosen,
          "reps": [{"id": "L0_0", "level": 0, "cube": [], "status": "hard"}],
          "stages": []}
    save(r, st)
    print("groups", len(seq), "x orbits", chosen)
    for k, (t, vs) in enumerate(seq):
        print(k, t, vs)


_SA = {}


def stab_act(r):
    if r not in _SA:
        S = stab(gvec(r))
        _SA[r] = (S, Act(S))
    return _SA[r]


def expand(st, level, statuses=("hard",)):
    """Split every rep of <level> whose status is in <statuses> on group <level>.  Each child,
    including the all-negative child of an S1 group, folds onto a canonical rep of level + 1."""
    r = st["r"]
    g = gvec(r)
    S, A = stab_act(r)
    gk, vs = st["groups"][level]
    keys = {A.key(x["cube"])[0]: x for x in st["reps"] if x["level"] == level + 1}
    nnext = len([x for x in st["reps"] if x["level"] == level + 1])
    todo = [x for x in st["reps"] if x["level"] == level and x["status"] in statuses]
    for x in todo:
        P = x["cube"]
        if gk == "s1":
            opts = [(P + [-u for u in vs[:i]] + [v], P + [v]) for i, v in enumerate(vs)]
            opts.append((P + [-u for u in vs], P + [-u for u in vs]))
        else:
            v = vs[0]
            opts = [(P + [v], P + [v]), (P + [-v], P + [-v])]
        ch = []
        for src, tgt0 in opts:
            cl = {clit(l) for l in tgt0}
            if any(-c in cl for c in cl):
                raise SystemExit(f"contradictory cube under {x['id']}")
            k, ic = A.key(tgt0)
            if k not in keys:
                rep = {"id": f"L{level + 1}_{nnext}", "level": level + 1, "cube": tgt0, "status": "new"}
                nnext += 1
                st["reps"].append(rep)
                keys[k] = rep
            rep = keys[k]
            _, ir = A.key(rep["cube"])
            q = compose(inverse(S[ic]), S[ir])
            if not foldOK(q, src, rep["cube"], g):
                q = next(p for p in S if foldOK(p, src, rep["cube"], g))
            ch.append({"src": src, "target": rep["id"], "perm": q})
        st["stages"].append({"rep": x["id"], "level": level, "group": [gk, vs], "children": ch})
        x["status"] = "expanded"
    return len(todo), nnext


def cmd_expand(r, level, force=False):
    st = load(r)
    n, m = expand(st, level, ("hard", "new") if force else ("hard",))
    save(r, st)
    print(f"level {level}: expanded {n}; level {level + 1}: {m} reps")


def cmd_jobs(r, level, out, include_negs=True):
    st = load(r)
    jobs = [(f"r{r:02d}_{x['id']}", x["cube"]) for x in st["reps"]
            if x["level"] == level and x["status"] == "new"]
    json.dump(jobs, open(out, "w"))
    print(len(jobs), "jobs ->", out)


def cmd_results(r, log):
    st = load(r)
    idx = {f"r{r:02d}_{x['id']}": x for x in st["reps"]}
    import ast
    n_ok = n_bad = 0
    for line in open(log):
        line = line.strip()
        if not line.startswith("{"):
            continue
        d = ast.literal_eval(line)
        x = idx.get(d["leaf_id"])
        if x is None:
            continue
        if d["ok"]:
            x["status"] = "drat"; x["drat_sha256"] = d.get("drat_sha256"); n_ok += 1
        else:
            if x["status"] != "drat":
                x["status"] = "hard"; n_bad += 1
    save(r, st)
    print("ok", n_ok, "hard", n_bad)


def cmd_stat(r):
    st = load(r)
    from collections import Counter
    c = Counter((x["level"], x["status"]) for x in st["reps"])
    for k in sorted(c):
        print(k, c[k])


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "init":
        cmd_init(int(a[1]), int(a[2]))
    elif a[0] == "expand":
        cmd_expand(int(a[1]), int(a[2]), "--force" in a)
    elif a[0] == "jobs":
        cmd_jobs(int(a[1]), int(a[2]), a[3], "--no-negs" not in a)
    elif a[0] == "results":
        cmd_results(int(a[1]), a[2])
    elif a[0] == "stat":
        cmd_stat(int(a[1]))
