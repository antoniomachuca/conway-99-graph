#!/usr/bin/env python3
"""prepare_and_upload_zenodo.py: Prepare and upload verified proof packages to Zenodo.

Language: Simplified Technical English (ASD-STE100).
- Sentences are short and direct.
- Vocabulary is clear and technical.
- Instructions are step-by-step and unambiguous.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT = Path(__file__).resolve().parents[1]
TOKEN_FILE = Path.home() / ".zenodo_token"
ZENODO_API_URL = "https://zenodo.org/api/deposit/depositions"

DEPOSITS_DIR = REPO_ROOT / "scratch" / "zenodo_deposits"


def get_token() -> str:
    return TOKEN_FILE.read_text().strip()


def curl_json(url: str, method: str = "GET", data: Dict[str, Any] | None = None) -> Dict[str, Any]:
    token = get_token()
    cmd = [
        "curl",
        "-s",
        "-X",
        method,
        "-H",
        f"Authorization: Bearer {token}",
        "-H",
        "Content-Type: application/json",
    ]
    if data is not None:
        cmd.extend(["-d", json.dumps(data)])
    cmd.append(url)

    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"CURL error: {proc.stderr}")
    return json.loads(proc.stdout)


def upload_file_to_bucket(bucket_url: str, file_path: Path) -> None:
    token = get_token()
    filename = file_path.name
    target_url = f"{bucket_url}/{filename}"
    size_mb = file_path.stat().st_size / (1024 * 1024)
    print(f"Uploading {filename} ({size_mb:.2f} MB)...", flush=True)

    cmd = [
        "curl",
        "-s",
        "-X",
        "PUT",
        "-H",
        f"Authorization: Bearer {token}",
        "-H",
        "Content-Type: application/octet-stream",
        "--upload-file",
        str(file_path),
        target_url,
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"Upload failed: {proc.stderr}")


def create_and_upload(title: str, description: str, keywords: List[str], folder: Path, publish: bool = False) -> Dict[str, Any]:
    print(f"\n==========================================")
    print(f"Starting Zenodo Deposition: {title}")
    print(f"==========================================")

    dep = curl_json(ZENODO_API_URL, method="POST", data={})
    dep_id = dep["id"]
    bucket_url = dep["links"]["bucket"]
    print(f"Deposition created with ID: {dep_id}")

    files = sorted([f for f in folder.glob("*") if f.is_file()])
    for f in files:
        upload_file_to_bucket(bucket_url, f)

    metadata = {
        "title": title,
        "upload_type": "dataset",
        "description": description,
        "creators": [{"name": "Machuca, Antonio"}],
        "access_right": "open",
        "license": "CC-BY-4.0",
        "keywords": keywords,
        "communities": [{"identifier": "zenodo"}],
    }

    print("Updating metadata in ASD-STE100...")
    update_url = f"{ZENODO_API_URL}/{dep_id}"
    updated = curl_json(update_url, method="PUT", data={"metadata": metadata})

    if publish:
        print(f"Publishing deposition {dep_id}...")
        pub_url = f"{ZENODO_API_URL}/{dep_id}/actions/publish"
        published = curl_json(pub_url, method="POST")
        doi = published.get("doi")
        print(f"SUCCESS: Published with DOI: {doi}")
        return published
    else:
        print(f"SUCCESS: Draft deposition prepared at: https://zenodo.org/deposit/{dep_id}")
        return updated


def prepare_order11_deposit() -> Path:
    target_dir = DEPOSITS_DIR / "order11"
    target_dir.mkdir(parents=True, exist_ok=True)

    print("Fetching compressed order-11 proof files from omarchy...")
    cmd = [
        "scp",
        "-o", "BatchMode=yes",
        "antoniomachuca@100.124.116.26:~/conway_kit/z11_lean_20261016/*.zst",
        str(target_dir),
    ]
    subprocess.run(cmd, check=True)

    # Copy local manifests and logs
    src_dir = REPO_ROOT / "proofs" / "z11_order11"
    for item in ["audit_manifest.json", "provenance.txt", "status.log", "z11_orbit9_sorted.check.log", "z11_orbit9_sorted.solver.log"]:
        p = src_dir / item
        if p.exists():
            shutil.copy2(p, target_dir / item)

    readme_content = """# Verification Certificates for Order-11 Automorphism Exclusion (Conway's 99-Graph)

## 1. Overview
This dataset contains the formal SAT refutations and DRAT verification certificates for order-11 automorphisms of Conway's 99-graph.
The mathematical reduction from the graph to the 9x9 orbit matrix is proved in Lean 4 without classical axioms.

## 2. Contents
- `z11_orbit9_sorted.cnf.zst`: Zstandard compressed DIMACS CNF formula (264,510 variables, 1,011,014 clauses).
- `z11_orbit9_sorted.drat.zst`: CaDiCaL 1.9.5 DRAT refutation proof.
- `z11_orbit9_sorted.kissat.drat.zst`: Kissat 4.0.4 independent DRAT refutation proof.
- `z11_orbit9_sorted.check.log`: drat-trim proof verification log (status: s VERIFIED).
- `audit_manifest.json`: Cryptographic SHA-256 checksums and provenance data.

## 3. How to Verify
Execute these steps to verify the refutation:
1. Decompress the CNF formula and the DRAT proof:
   `unzstd z11_orbit9_sorted.cnf.zst`
   `unzstd z11_orbit9_sorted.drat.zst`
2. Run drat-trim to verify the proof:
   `drat-trim z11_orbit9_sorted.cnf z11_orbit9_sorted.drat`
3. Verify that the output prints `s VERIFIED` and exits with code 0.
"""
    (target_dir / "README.md").write_text(readme_content)
    return target_dir


def prepare_t27_deposit() -> Path:
    target_dir = DEPOSITS_DIR / "z3_fpf_t27"
    target_dir.mkdir(parents=True, exist_ok=True)

    src_dir = REPO_ROOT / "proofs" / "z3_fpf_t27"

    print("Compressing and copying T=27 proof files...")
    # Copy manifests and logs
    for f in src_dir.glob("*.log"):
        shutil.copy2(f, target_dir / f.name)
    for f in src_dir.glob("*.sha256"):
        shutil.copy2(f, target_dir / f.name)
    shutil.copy2(src_dir / "audit_manifest.json", target_dir / "audit_manifest.json")
    if (src_dir / "S10.drat.zst").exists():
        shutil.copy2(src_dir / "S10.drat.zst", target_dir / "S10.drat.zst")

    # Compress B6..B11 DRAT files if uncompressed
    for case in ["B6", "B7", "B8", "B9", "B11"]:
        drat_src = src_dir / f"{case}.drat"
        zst_dest = target_dir / f"{case}.drat.zst"
        if drat_src.exists() and not zst_dest.exists():
            print(f"Compressing {case}.drat...")
            subprocess.run(["zstd", "-q", "-19", "-f", str(drat_src), "-o", str(zst_dest)], check=True)

    readme_content = """# Verification Certificates for Order-3 Trace-81 (T=27) Automorphism Exclusion

## 1. Overview
This dataset contains the formal SAT refutations and DRAT verification certificates for the T=27 branch of order-3 automorphisms of Conway's 99-graph.
The Lean 4 library proves that any fixed-point-free order-3 automorphism has triangle count T in {6, 27}.
This package contains all six certified refutations for T=27 (B6, B7, B8, B9, B11, S10).

## 2. Contents
- `B6.drat.zst` to `B11.drat.zst`: Zstandard compressed DRAT proofs generated by CaDiCaL 1.9.5.
- `S10.drat.zst`: DRAT proof for subcase S10.
- `*.check.log`: drat-trim verification logs confirming `s VERIFIED` for all instances.
- `audit_manifest.json`: Complete cryptographic hashes, solve times, and verification metadata.

## 3. How to Verify
Execute these steps to verify any subcase (example with B6):
1. Decompress the DRAT proof:
   `unzstd B6.drat.zst`
2. Run drat-trim:
   `drat-trim B6.cnf B6.drat`
3. Verify that the output prints `s VERIFIED` and exits with code 0.
"""
    (target_dir / "README.md").write_text(readme_content)
    return target_dir


def main():
    DEPOSITS_DIR.mkdir(parents=True, exist_ok=True)

    # 1. Order 11
    dir11 = prepare_order11_deposit()
    desc11 = (
        "<p>This dataset provides formal SAT refutations and DRAT verification certificates for order-11 automorphisms "
        "of Conway's 99-graph (strongly regular graph srg(99, 14, 1, 2)). "
        "The Lean 4 formalization library proves that the nonexistence of order-11 automorphisms reduces to the unsatisfiability "
        "of the 9x9 orbit matrix formula cnfZ11 without classical axioms. "
        "Both CaDiCaL 1.9.5 and Kissat 4.0.4 refute the formula (s UNSATISFIABLE). "
        "The drat-trim proof checker verifies the DRAT proofs (s VERIFIED). "
        "All files include SHA-256 cryptographic checksums for exact reproducibility.</p>"
    )
    res11 = create_and_upload(
        title="Conway's 99-Graph Problem: SAT Refutations and DRAT Verification Certificates for Order-11 Automorphisms",
        description=desc11,
        keywords=["Conway 99-graph", "strongly regular graph", "automorphism group", "SAT solving", "DRAT certificate", "formal verification", "Lean 4"],
        folder=dir11,
        publish=True,
    )

    # 2. T=27
    dir27 = prepare_t27_deposit()
    desc27 = (
        "<p>This dataset contains the formal SAT refutations and DRAT verification certificates for the T=27 branch "
        "of fixed-point-free order-3 automorphisms of Conway's 99-graph. "
        "The Lean 4 formal library proves that any fixed-point-free automorphism of order 3 has triangle count T in {6, 27}. "
        "The T=27 branch reduces to six finite CNF formulas (B6, B7, B8, B9, B11, S10). "
        "CaDiCaL 1.9.5 refutes all six formulas (s UNSATISFIABLE). "
        "The drat-trim tool independently verifies all six DRAT proofs (s VERIFIED, exit code 0). "
        "Cryptographic SHA-256 manifests ensure data integrity and full reproducibility.</p>"
    )
    res27 = create_and_upload(
        title="Conway's 99-Graph Problem: SAT Refutations and DRAT Verification Certificates for Order-3 Automorphisms with Trace 81 (T=27)",
        description=desc27,
        keywords=["Conway 99-graph", "strongly regular graph", "automorphism group", "SAT solving", "DRAT certificate", "formal verification", "Lean 4"],
        folder=dir27,
        publish=True,
    )

    print("\n==========================================")
    print("ALL ZENODO DEPOSITIONS COMPLETED SUCCESSFULLY")
    print(f"Deposition 1 (Order 11): DOI {res11.get('doi')} | ID {res11.get('id')}")
    print(f"Deposition 2 (T=27):     DOI {res27.get('doi')} | ID {res27.get('id')}")
    print("==========================================")


if __name__ == "__main__":
    main()
