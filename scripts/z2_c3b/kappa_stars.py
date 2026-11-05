#!/usr/bin/env python3
"""Calibration stars at line 0, m = 7.

Spec: h1_prep (H1, coder)
"""
import argparse
import collections
import json
import os
import random
import sys
from typing import Any, Dict, List, Set, Tuple

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "../..")))
from scripts.z2_isolated_line.phi_search import formulas_perm
from scripts.z2_kempty_stars.star_classes import generate_matchings, matching_to_perm

DEFAULT_OUT = os.path.expanduser("~/conway_scratch/c3b_20261104/kappa_stars.jsonl")


def sample_calibration_stars(seed: int = 43, target_per_kappa: int = 15) -> Tuple[List[Dict[str, Any]], Dict[str, int]]:
    """Sample uniformly at random until target_per_kappa stars with kappa=1 and kappa=2 are found."""
    raw_matchings = generate_matchings(12)
    matchings = [matching_to_perm(m) for m in raw_matchings]

    rng = random.Random(seed)

    k1_stars: List[Dict[str, Any]] = []
    k2_stars: List[Dict[str, Any]] = []

    rejections: Dict[str, int] = collections.defaultdict(int)
    trials = 0

    while len(k1_stars) < target_per_kappa or len(k2_stars) < target_per_kappa:
        trials += 1
        mu = rng.choice(matchings)
        nu = rng.choice(matchings)

        # Common twin pairs: j in 0..5 with mu[2j] == 2j+1 and nu[2j] == 2j+1
        common_twins = [j for j in range(6) if mu[2 * j] == 2 * j + 1 and nu[2 * j] == 2 * j + 1]
        kappa = len(common_twins)

        if kappa not in (1, 2):
            rejections["kappa_not_1_or_2"] += 1
            continue

        if kappa == 1 and len(k1_stars) >= target_per_kappa:
            rejections["kappa_1_already_full"] += 1
            continue
        if kappa == 2 and len(k2_stars) >= target_per_kappa:
            rejections["kappa_2_already_full"] += 1
            continue

        R, N = formulas_perm(mu, nu)
        if (N < 0).any():
            rejections["N_negative"] += 1
            continue

        if any(col_sum % 2 != 0 for col_sum in R.sum(axis=0)):
            rejections["R_colsum_odd"] += 1
            continue

        star_record = {
            "mu": list(mu),
            "nu": list(nu),
            "kappa": kappa,
            "common_twins": common_twins,
            "Nmin": int(N.min()),
        }

        if kappa == 1:
            star_record["id"] = f"k1_{len(k1_stars)}"
            k1_stars.append(star_record)
        else:
            star_record["id"] = f"k2_{len(k2_stars)}"
            k2_stars.append(star_record)

    all_stars = k1_stars + k2_stars
    rejections["total_trials"] = trials
    return all_stars, dict(rejections)


def main() -> None:
    parser = argparse.ArgumentParser(description="Sample calibration stars at line 0, m = 7")
    parser.add_argument("--seed", type=int, default=43, help="Random seed (default 43)")
    parser.add_argument("--count", type=int, default=15, help="Target stars per kappa (default 15)")
    parser.add_argument("--out", type=str, default=DEFAULT_OUT, help="Output JSONL path")

    args = parser.parse_args()

    stars, rejections = sample_calibration_stars(seed=args.seed, target_per_kappa=args.count)

    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w") as f:
        for s in stars:
            f.write(json.dumps(s) + "\n")

    print(f"Generated {len(stars)} calibration stars ({args.count} with kappa=1, {args.count} with kappa=2).")
    print(f"Written to: {args.out}")
    print(f"Rejection statistics: {rejections}")


if __name__ == "__main__":
    main()
