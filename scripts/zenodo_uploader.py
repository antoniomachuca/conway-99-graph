#!/usr/bin/env python3
"""zenodo_uploader.py: Open-access research data publisher for Conway's 99-Graph Problem.

Complies with ASD-STE100 (Simplified Technical English) specifications:
- Short, active-voice declarative sentences.
- Explicit technical terms and procedural steps.
- Complete cryptographic manifests and reproduction instructions.
"""

from __future__ import annotations

import json
import mimetypes
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT = Path(__file__).resolve().parents[1]
TOKEN_FILE = Path.home() / ".zenodo_token"

ZENODO_API_URL = "https://zenodo.org/api/deposit/depositions"


def get_token() -> str:
    if not TOKEN_FILE.exists():
        raise FileNotFoundError(f"Zenodo API token not found at {TOKEN_FILE}")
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
    try:
        return json.loads(proc.stdout)
    except json.JSONDecodeError:
        raise RuntimeError(f"Failed to decode JSON from Zenodo: {proc.stdout}")


def upload_file_to_bucket(bucket_url: str, file_path: Path) -> Dict[str, Any]:
    token = get_token()
    filename = file_path.name
    target_url = f"{bucket_url}/{filename}"
    print(f"Uploading {filename} ({file_path.stat().st_size / (1024*1024):.2f} MB)...", flush=True)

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
    return json.loads(proc.stdout)


def create_deposition(metadata: Dict[str, Any], files: List[Path], publish: bool = False) -> Dict[str, Any]:
    print("Creating draft deposition on Zenodo...", flush=True)
    dep = curl_json(ZENODO_API_URL, method="POST", data={})
    dep_id = dep["id"]
    bucket_url = dep["links"]["bucket"]
    print(f"Created deposition ID: {dep_id}", flush=True)

    for f in files:
        upload_file_to_bucket(bucket_url, f)

    print("Submitting metadata in ASD-STE100 format...", flush=True)
    update_url = f"{ZENODO_API_URL}/{dep_id}"
    updated = curl_json(update_url, method="PUT", data={"metadata": metadata})

    if publish:
        print(f"Publishing deposition {dep_id}...", flush=True)
        pub_url = f"{ZENODO_API_URL}/{dep_id}/actions/publish"
        published = curl_json(pub_url, method="POST")
        print(f"Deposition published successfully! DOI: {published.get('doi')}", flush=True)
        return published
    else:
        print(f"Draft deposition ready. URL: https://zenodo.org/deposit/{dep_id}", flush=True)
        return updated
