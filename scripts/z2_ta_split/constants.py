"""
Constants and variable mappings for Z2 Twin-Line Split Probes (Prompt 40).
"""

from pathlib import Path

# Total number of variables in cnfZ2K2
NVARS = 963144

# Base CNF paths
SCRATCH_DIR = Path.home() / "conway_scratch" / "ta_split_20261104"
KTYPE_V2_DIR = Path.home() / "conway_scratch" / "z2_ktype_v2_20261029"
Z2K_BASE = KTYPE_V2_DIR / "Z2K_base.cnf"
CUT_TAIL_V2 = KTYPE_V2_DIR / "cut_tail_v2.cnf"

# 21 edges in lexicographic order on {0..6}
# c = 0..20: (e1, e2) with e1 < e2
EDGE_PAIRS = [
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),  # 0..5
    (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),          # 6..10
    (2, 3), (2, 4), (2, 5), (2, 6),                  # 11..14
    (3, 4), (3, 5), (3, 6),                          # 15..17
    (4, 5), (4, 6),                                  # 18..19
    (5, 6),                                          # 20
]

# Variable mapping: (e, s) -> variable ID of oL(e, s)
# Verified in Lean:
# oL(e, s) = xl (fv (2e) (2s)) (fv (2e) (2s + 1))
# Exact table evaluated via Lean kernel:
OL_VAR_TABLE = {
    # c: {e1, e2} -> (oL(e1, e2), oL(e2, e1))
    0: (2, 13),
    1: (172, 183),
    2: (342, 353),
    3: (512, 523),
    4: (682, 693),
    5: (852, 863),
    6: (2042, 2051),
    7: (2212, 2221),
    8: (2382, 2391),
    9: (2552, 2561),
    10: (2722, 2731),
    11: (3742, 3749),
    12: (3912, 3919),
    13: (4082, 4089),
    14: (4252, 4259),
    15: (5102, 5107),
    16: (5272, 5277),
    17: (5442, 5447),
    18: (6122, 6125),
    19: (6292, 6295),
    20: (6802, 6803),
}

# Mapping from ordered pair (e, s) to variable ID
PAIR_TO_OL_VAR = {}
for c, (e1, e2) in enumerate(EDGE_PAIRS):
    v12, v21 = OL_VAR_TABLE[c]
    PAIR_TO_OL_VAR[(e1, e2)] = v12
    PAIR_TO_OL_VAR[(e2, e1)] = v21

# K-edge indices (0..20) for sparse types r00..r07
K_TYPES = {
    0: [],                    # empty (0 edges)
    1: [0],                   # P2: {0, 1}
    2: [0, 6],                # P3: {0, 1}, {1, 2}
    3: [0, 11],               # 2P2: {0, 1}, {2, 3}
    4: [0, 1, 6],             # C3: {0, 1}, {0, 2}, {1, 2}
    5: [0, 6, 11],            # P4: {0, 1}, {1, 2}, {2, 3}
    6: [0, 6, 15],            # P2+P3: {0, 1}, {1, 2}, {3, 4}
    7: [0, 11, 18],           # 3P2: {0, 1}, {2, 3}, {4, 5}
}

# Dense types for cross-checking
DENSE_K_TYPES = {
    13: [0, 6, 15, 20],
    19: [0, 6, 11, 15, 20],
    27: [0, 2, 6, 11, 18, 19, 20],
}

# Base clause counts before units:
# Z2K_base: 1897812
# cut_tail_v2: 12642
# Sum: 1910454
BASE_CLAUSES_COUNT = 1897812
CUT_TAIL_CLAUSES_COUNT = 12642
BASE_PLUS_CUT_COUNT = BASE_CLAUSES_COUNT + CUT_TAIL_CLAUSES_COUNT  # 1910454

# Unit counts from MANIFEST.tsv:
# r00: 203 units -> total 1910657
# r01: 204 units -> total 1910658
# r02: 191 units -> total 1910645
# r03: 205 units -> total 1910659
# r04: 164 units -> total 1910618
# r05: 178 units -> total 1910632
# r06: 192 units -> total 1910646
# r07: 206 units -> total 1910660
UNITS_COUNT = {
    0: 203,
    1: 204,
    2: 191,
    3: 205,
    4: 164,
    5: 178,
    6: 192,
    7: 206,
}

# Stab(K) orbit representatives on ordered non-K pairs (from dual-method verification):
STAB_K_ORBITS = {
    0: [(0, 1)],
    1: [(0, 2), (2, 0), (2, 3)],
    2: [(0, 2), (0, 3), (1, 3), (3, 0), (3, 1), (3, 4)],
    3: [(0, 2), (0, 4), (4, 0), (4, 5)],
    4: [(0, 3), (3, 0), (3, 4)],
    5: [(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (4, 0), (4, 1), (4, 5)],
    6: [(0, 2), (0, 3), (0, 5), (1, 3), (1, 5), (3, 0), (3, 1), (3, 5), (5, 0), (5, 1), (5, 3), (5, 6)],
    7: [(0, 2), (0, 6), (6, 0)],
}
