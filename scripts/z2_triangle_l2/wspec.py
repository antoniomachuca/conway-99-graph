"""Check: spectrum of A_W (far set of a triangle) vs link spectrum, on real srg(n,k,1,2)."""
import sys, random
import numpy as np
sys.path.insert(0, "scripts/z2_triangle_l2")
from plant import load, triangles
path = sys.argv[1]; ntri = int(sys.argv[2])
adj = load(path); n = len(adj); k = len(adj[0])
A = np.zeros((n, n), dtype=int)
for a in adj:
    for b in adj[a]: A[a, b] = 1
tris = triangles(adj); random.Random(1).shuffle(tris)
r1 = (-1 + np.sqrt(1 + 4*(k-2)))/2; r2 = (-1 - np.sqrt(1 + 4*(k-2)))/2
for (a, b, c) in tris[:ntri]:
    D = {a, b, c}
    X = sorted((adj[a] | adj[b] | adj[c]) - D)
    W = sorted(set(range(n)) - D - set(X))
    AX = A[np.ix_(X, X)]; AW = A[np.ix_(W, W)]
    th = np.sort(np.linalg.eigvalsh(AX)); ph = np.sort(np.linalg.eigvalsh(AW))
    # components of link
    comp = 0; seen = set()
    for x in range(len(X)):
        if x in seen: continue
        comp += 1; st = [x]; seen.add(x)
        while st:
            u = st.pop()
            for v in np.nonzero(AX[u])[0]:
                if v not in seen: seen.add(v); st.append(v)
    rr = comp
    # predicted: remove 3^r and 0^2 from link spectrum, map to -1-theta
    th_l = list(th)
    for val, m in ((3.0, rr), (0.0, 2)):
        for _ in range(m):
            i = int(np.argmin([abs(t - val) for t in th_l])); assert abs(th_l[i]-val) < 1e-8; th_l.pop(i)
    pred_rng = [-1 - t for t in th_l]
    rest = list(ph)
    for p in pred_rng + [k - 6]:
        i = int(np.argmin([abs(q - p) for q in rest])); 
        if abs(rest[i]-p) > 1e-6: print("MISMATCH", p); break
        rest.pop(i)
    na = sum(abs(q - r1) < 1e-6 for q in rest); nb = sum(abs(q - r2) < 1e-6 for q in rest)
    print(f"tri {a,b,c} r={rr} |W|={len(W)} leftover={len(rest)} mult(r1={r1:.0f})={na} mult(r2={r2:.0f})={nb} other={len(rest)-na-nb}")
