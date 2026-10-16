"""Regression test for scripts/build_z3_fixed3_orbit_matrix_cnf.py.

Before 2026-10-16 the per-orbit at-most-2 counters were built with a fixed
top_id that was never advanced, so all 20 counters shared their auxiliary
variables. The resulting CNFs (tr04/tr18/tr32) were refuted through that
sharing alone (43-clause DRAT core), not through the orbit-matrix equations.

This test records every CardEnc.atmost call made by the generator and checks
that the auxiliary variables of different calls are pairwise disjoint and do
not overlap the variables allocated before the call.
"""

import inspect
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import scripts.build_z3_fixed3_orbit_matrix_cnf as gen


class TestFixed3OrbitMatrixAuxVars(unittest.TestCase):
    def test_atmost_counters_use_fresh_aux_variables(self):
        calls = []
        real_atmost = gen.CardEnc.atmost

        def recording_atmost(lits, bound, top_id, **kw):
            enc = real_atmost(lits=lits, bound=bound, top_id=top_id, **kw)
            if inspect.stack()[1].filename != gen.__file__:
                return enc  # internal call (e.g. from CardEnc.equals)
            used = {abs(l) for cl in enc.clauses for l in cl}
            calls.append((top_id, used - {abs(l) for l in lits}))
            return enc

        gen.CardEnc.atmost = recording_atmost
        try:
            gen.build_fixed3_orbit_matrix_cnf(4)
        finally:
            gen.CardEnc.atmost = real_atmost

        self.assertEqual(len(calls), 20, "one at-most-2 counter per W orbit")
        seen = set()
        for top_id, aux in calls:
            self.assertTrue(all(v > top_id for v in aux), "aux variable not above top_id")
            self.assertFalse(aux & seen, "aux variables shared between counters")
            seen |= aux


if __name__ == "__main__":
    unittest.main()
