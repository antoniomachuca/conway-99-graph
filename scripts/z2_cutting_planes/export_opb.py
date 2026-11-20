"""Write an optsys OPB with no parity reduction.

  python3 -I export_opb.py k3 INDEX PATH
  python3 -I export_opb.py class INDEX PATH
  python3 -I export_opb.py gamma PATH

Gamma also writes PATH.point with one 0/1 entry per line, the known solution.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib  # noqa: E402


def main():
    kind = sys.argv[1]
    if kind == "gamma":
        import controls
        rows, x, meta = controls.build_gamma(50)
        path = sys.argv[2]
        lib.write_opb(rows, path)
        ok, info = lib.opb_matches(rows, path)
        with open(path + ".point", "w") as fh:
            for v in x:
                fh.write(f"{int(v)}\n")
        print({"kind": "gamma", "opb": path, "match": ok, "info": info, "meta": meta})
        return 0 if ok else 1
    idx = int(sys.argv[2])
    path = sys.argv[3]
    rows, meta = lib.build_star(idx, kind)
    lib.write_opb(rows, path)
    ok, info = lib.opb_matches(rows, path)
    print({"kind": kind, "class": idx, "opb": path, "bytes": os.path.getsize(path),
           "match": ok, "info": info, "meta": meta})
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
