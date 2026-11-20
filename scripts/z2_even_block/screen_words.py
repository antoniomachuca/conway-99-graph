"""Lead C screen, second pass: involutive words in mu_p, nu_p, tau as edge pairings.  EXPLORED tool.

  python3 -I screen_words.py Q0_CTL.pkl MAXLEN

A palindromic word of odd length in the involutions mu = mu_p, nu = nu_p, tau (no letter twice in
a row) is an involution of the points Y off E_e.  It pairs the non-K edges at e if it commutes
with tau on Y and its fixed edges (edges mapped onto themselves) are exactly K_e.  For every such
word up to length MAXLEN, count the control anchors with at least one non-K edge where this holds.
"""
import itertools
import pickle
import sys
from collections import Counter


def words(maxlen):
    letters = "mnt"
    for half in range(0, maxlen // 2 + 1):
        for left in itertools.product(letters, repeat=half):
            for mid in letters:
                w = list(left) + [mid] + list(reversed(left))
                if all(a != b for a, b in zip(w, w[1:])):
                    yield "".join(w)


def main():
    C = pickle.load(open(sys.argv[1], "rb"))
    maxlen = int(sys.argv[2])
    W = sorted(set(words(maxlen)), key=lambda w: (len(w), w))
    ok = Counter()
    total = Counter()
    for c in C:
        m = c["m"]
        K = {tuple(sorted(p)) for p in c["K"]}
        for e in range(m):
            p = 2 * e
            Y = [z for z in range(2 * m) if z // 2 != e]
            Ke = {s for s in range(m) if s != e and tuple(sorted((e, s))) in K}
            if len(Ke) == m - 1:
                continue
            maps = {"m": c["mu"][p], "n": c["nu"][p], "t": {z: z ^ 1 for z in Y}}
            total[c["graph"]] += 1
            for w in W:
                img = {}
                for z in Y:
                    y = z
                    for a in reversed(w):
                        y = maps[a][y]
                    img[z] = y
                if any(img[z ^ 1] != img[z] ^ 1 for z in Y):
                    continue
                fixed = {s for s in range(m) if s != e and img[2 * s] // 2 == s}
                if fixed == Ke:
                    ok[(w, c["graph"])] += 1
    print("anchors with a non-K edge:", dict(total))
    good = []
    for w in W:
        row = {g: ok[(w, g)] for g in total}
        if any(row.values()):
            print(f"  {w}: {row}")
        if all(row[g] == total[g] for g in total):
            good.append(w)
    print("words that pair the non-K edges at every such anchor:", good)


if __name__ == "__main__":
    main()
