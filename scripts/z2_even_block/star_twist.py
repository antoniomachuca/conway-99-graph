"""Star statistics of the (5,1) classes of star_classes.py.  EXPLORED tool.

  python3 -I star_twist.py CLASSES.json [OUT.json]

For each class (mu, nu on the 2n local points of the free edges, x' = x ^ 1), report:
  * twisted: some x has nu(x) = mu(x') and nu(x') = mu(x) (excluded by Conway/Z2Twist.lean
    `no_twist`; in the option system it is the C4 row (x, x) with right-hand side -1);
  * f: the number of non-twin pairs common to mu and nu (|Fix(mu nu)| = 2 kappa + 2 f);
  * fix_tau: whether Fix(mu nu) on the free edges is closed under x -> x';
  * the block type (A: mu twin only, B: nu twin only, Z: neither) and the orbit size.
Prints totals over classes and over stars (orbit sizes); OUT.json gets the per-class records.
"""
import json
import sys
from collections import Counter


def twisted(mu, nu):
    return any(nu[x] == mu[x ^ 1] and nu[x ^ 1] == mu[x] for x in range(len(mu)))


def stats(c):
    mu, nu = c["mu"], c["nu"]
    n2 = len(mu)
    fix = {x for x in range(n2) if mu[x] == nu[x]}
    typ = "".join("K" if mu[2 * j] == 2 * j + 1 and nu[2 * j] == 2 * j + 1 else
                  "A" if mu[2 * j] == 2 * j + 1 else "B" if nu[2 * j] == 2 * j + 1 else "Z"
                  for j in range(n2 // 2))
    return {"twisted": twisted(mu, nu), "f": sum(1 for x in fix if mu[x] != x ^ 1) // 2,
            "fix_tau": all((x ^ 1) in fix for x in fix), "type": "".join(sorted(typ)),
            "orbit": c["orbit"]}


def main():
    C = json.load(open(sys.argv[1]))["classes"]
    recs = [dict(stats(c), cls=i) for i, c in enumerate(C)]
    tw = [r["cls"] for r in recs if r["twisted"]]
    print(f"classes {len(recs)}, stars {sum(r['orbit'] for r in recs)}")
    print(f"twisted classes {len(tw)}, stars {sum(recs[i]['orbit'] for i in tw)}: {tw}")
    keep = [r for r in recs if not r["twisted"]]
    print(f"untwisted classes {len(keep)}, stars {sum(r['orbit'] for r in keep)}")
    for key in ("type", "f", "fix_tau"):
        cl = Counter(r[key] for r in keep)
        st = Counter()
        for r in keep:
            st[r[key]] += r["orbit"]
        print(f"untwisted by {key}: " + ", ".join(f"{k}: {cl[k]} classes / {st[k]} stars"
                                                  for k in sorted(cl, key=str)))
    if len(sys.argv) > 2:
        with open(sys.argv[2], "w") as fh:
            json.dump(recs, fh)


if __name__ == "__main__":
    main()
