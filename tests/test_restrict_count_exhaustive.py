# Exhaustive check of restrict_count: an assignment of xs extends to a model iff its count is allowed.
import itertools, importlib.util, sys
from pathlib import Path
spec = importlib.util.spec_from_file_location("g", sys.argv[1] if len(sys.argv) > 1 and sys.argv[1].endswith(".py") else str(Path(__file__).resolve().parents[1] / "scripts" / "build_zp_fpf_groupring_cnf.py"))
g = importlib.util.module_from_spec(spec); spec.loader.exec_module(g)
from pysat.formula import IDPool
from pysat.solvers import Solver
bad = 0; checked = 0
for n in range(1, 8):
    for allowed in [set(), {0}, {1}, {1, 8}, {0, n}, set(range(0, n + 1, 2)), {n}]:
        pool = IDPool(); xs = [pool.id(("x", i)) for i in range(n)]; cls = []
        g.restrict_count(pool, cls, xs, allowed, ("c",))
        with Solver(name="cadical153", bootstrap_with=cls) as S:
            for bits in itertools.product([0, 1], repeat=n):
                assum = [x if b else -x for x, b in zip(xs, bits)]
                ok = S.solve(assumptions=assum)
                checked += 1
                if ok != (sum(bits) in allowed):
                    bad += 1
print("checked", checked, "mismatches", bad)
