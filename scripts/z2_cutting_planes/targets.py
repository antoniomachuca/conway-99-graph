"""{0,1/2} and mod-3/mod-4 rounds on the prompt 36 target classes.  EXPLORED.

  python3 -I targets.py 0 181 245 153 141 12

One class at a time, in process.  Writes one JSON summary per class under
~/conway_scratch/cutting_planes_20261031/targets/.  Does not start a second class
if OUT/stop exists.
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib  # noqa: E402

OUT = os.path.join(lib.OUT, "targets")


def slim(rec):
    out = json.loads(json.dumps(rec, default=str))
    par = out.get("parity") or {}
    par.pop("rows", None)
    return out


def one(idx):
    rows, meta = lib.build_star(idx, "class")
    if meta["f_e"] is None:
        raise SystemExit("missing f_e")
    rec = lib.run_rounds(rows, do_mod=True)
    rec["meta"] = meta
    path = os.path.join(OUT, f"c{idx:03d}.json")
    with open(path, "w") as fh:
        json.dump(slim(rec), fh)
    mod3 = rec.get("mod3") or {}
    mod4 = rec.get("mod4") or {}
    print(json.dumps({
        "class": idx,
        "f_e": meta["f_e"],
        "type0": meta["type0"],
        "twisted": meta["twisted"],
        "orbit": meta["orbit"],
        "verdict": rec["verdict"],
        "lp": rec.get("lp"),
        "negative_row": rec.get("negative_row"),
        "rounds": rec.get("rounds"),
        "n_cuts": rec.get("n_cuts"),
        "gf2_rank": rec["parity"]["rank"],
        "mod3": mod3.get("verdict"),
        "mod4": mod4.get("verdict"),
        "mod4_reason": mod4.get("reason"),
        "modk_pairs": rec.get("modk_pairs"),
        "wall_s": rec["wall_s"],
    }), flush=True)


def main():
    os.makedirs(OUT, exist_ok=True)
    for arg in sys.argv[1:]:
        if os.path.exists(os.path.join(OUT, "stop")):
            print("stop file found", flush=True)
            return 0
        one(int(arg))
    return 0


if __name__ == "__main__":
    sys.exit(main())
