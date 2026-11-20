"""Python mirror of the Lean definitions used by the r07 symmetry bridge (tables exported from
Lean 2026-11-20).  Every fold found here is re-checked in the Lean kernel by `foldOK`."""
import itertools

NEP = [(a, b) for a in range(14) for b in range(14) if a < b and a // 2 != b // 2]
PIDX = {p: i for i, p in enumerate(NEP)}
REP = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33,
       44, 45, 46, 47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81]
ORB = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 22, 23, 24, 25, 26, 27, 28,
       29, 23, 22, 25, 24, 27, 26, 29, 28, 30, 31, 32, 33, 34, 35, 31, 30, 33, 32, 35, 34, 36, 37,
       38, 39, 37, 36, 39, 38, 40, 41, 41, 40]
FLIP = [13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 35,
        34, 37, 36, 39, 38, 41, 40, 43, 42, 25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 53, 52, 55, 54,
        57, 56, 59, 58, 45, 44, 47, 46, 49, 48, 51, 50, 67, 66, 69, 68, 71, 70, 61, 60, 63, 62, 65,
        64, 77, 76, 79, 78, 73, 72, 75, 74, 83, 82, 81, 80]
G7 = [c in (0, 11, 18) for c in range(21)]
tw = lambda a: 2 * (a // 2) + (1 - a % 2)
assert all(FLIP[i] == PIDX[tuple(sorted((tw(a), tw(b))))] for i, (a, b) in enumerate(NEP))
assert all(ORB[REP[o]] == o and ORB[FLIP[REP[o]]] == o for o in range(42))

def xvar(y, z):
    return 1 + 84 * min(y, z) + max(y, z)

def rho(p, y):
    a, b = NEP[y]
    return PIDX[tuple(sorted((p[a], p[b])))]

def permOK(p):
    return sorted(p) == list(range(14)) and all(p[tw(a)] == tw(p[a]) for a in range(14))

def fixG(p, g=G7):
    return all(g[c] == g[ORB[rho(p, REP[2 * c])] // 2] for c in range(21))

def mapLit(p, l):
    v = abs(l)
    a, b = ((v - 1) // 84) % 84, (v - 1) % 84
    assert xvar(a, b) == v
    w = xvar(rho(p, a), rho(p, b))
    return w if l > 0 else -w

def foldOK(p, src, tgt, g=G7):
    s = set(src)
    return permOK(p) and fixG(p, g) and all(mapLit(p, l) in s for l in tgt)

def stab():
    """All matching-preserving permutations of 14 points that fix the K-vector."""
    out = []
    for perm in itertools.permutations(range(7)):
        if not all(G7[c] == G7[c] for c in range(21)):
            pass
        for flips in range(128):
            p = [0] * 14
            for e in range(7):
                f = (flips >> e) & 1
                p[2 * e] = 2 * perm[e] + f
                p[2 * e + 1] = 2 * perm[e] + 1 - f
            if fixG(p):
                out.append(p)
    return out

def s1_group(o_row, o_lo, o_hi):
    u = REP[o_row]
    return [xvar(u, REP[o_lo]), xvar(u, FLIP[REP[o_lo]]), xvar(u, REP[o_hi]), xvar(u, FLIP[REP[o_hi]])]

def dec(v):
    return ((v - 1) // 84) % 84, (v - 1) % 84

def flipLit(l):
    a, b = dec(abs(l))
    w = xvar(FLIP[a], FLIP[b])
    return w if l > 0 else -w

def foldOK2(p, src, tgt, g=G7):
    s = set(src)
    return permOK(p) and fixG(p, g) and all(
        mapLit(p, l) in s or flipLit(mapLit(p, l)) in s for l in tgt)
