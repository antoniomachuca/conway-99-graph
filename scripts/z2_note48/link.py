"""Note 48 §2. Random k = 14 link: three parts of size 12.

Three within-part fixed-point-free involutions tau_A, tau_B, tau_C, and one
permutation s for the B-C matching. The A-B and A-C matchings are the identity
on the labels. Seed and sample size are the two arguments.

Edge bounds and same-part bounds hold for every draw of this construction.
Only non-edges with endpoints in different parts can fail the count of two.
"""
import collections
import random
import sys

rng = random.Random(int(sys.argv[1]))
N = int(sys.argv[2])
z = 12


def fpf():
    p = list(range(z))
    rng.shuffle(p)
    t = [0] * z
    for i in range(0, z, 2):
        t[p[i]], t[p[i + 1]] = p[i + 1], p[i]
    return t


T = collections.Counter()
for _ in range(N):
    tau = [fpf(), fpf(), fpf()]
    s = list(range(z))
    rng.shuffle(s)
    adj = collections.defaultdict(set)

    def add(u, v):
        adj[u].add(v)
        adj[v].add(u)

    for P in range(3):
        for i in range(z):
            add((P, i), (P, tau[P][i]))
    for i in range(z):
        add((0, i), (1, i))
        add((0, i), (2, i))
        add((1, i), (2, s[i]))
    V = list(adj)
    bad = collections.Counter()
    for a in range(len(V)):
        for b in range(a + 1, len(V)):
            u, v = V[a], V[b]
            c = len(adj[u] & adj[v])
            if v in adj[u]:
                key = "edge same part" if u[0] == v[0] else "edge cross"
                limit = 0 if u[0] == v[0] else 1
                bad[key] += c > limit
            else:
                key = "nonedge same part" if u[0] == v[0] else "nonedge cross"
                limit = 1 if u[0] == v[0] else 2
                bad[key] += c > limit
    for k, v in bad.items():
        T[k + " draws"] += v > 0
    T["ok draws"] += sum(bad.values()) == 0
print(dict(T))
