#!/usr/bin/env python3
"""Lean 4 Pure-Remote Lake Configuration & Public Theorem Index B3 Verifier (Pass-5B).

Python 3.10+ stdlib only, zero bare `assert`s, UTF-8 NFC LF-only.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re


def _fail(msg: str) -> None:
    raise SystemExit(f"LAKE_PTI_FAIL: {msg}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Verify pure-remote lakefile.toml, lake-manifest.json, lean-toolchain, and public_theorem_index.json.")
    ap.add_argument("--repo-root", default=".")
    args = ap.parse_args(argv)

    root = Path(args.repo_root).resolve()
    cfg = json.loads((root / ".github" / "release_upstreams.json").read_text(encoding="utf-8"))
    if not cfg.get("has_lean", False):
        print("LAKE_PTI_SKIPPED_PURE_PYTHON", cfg["repo"])
        return 0

    lf_p = root / "lakefile.toml"
    lm_p = root / "lake-manifest.json"
    tc_p = root / "lean-toolchain"
    pti_p = root / "public_theorem_index.json"
    for p in (lf_p, lm_p, tc_p, pti_p):
        if not p.is_file():
            _fail(f"Missing required Lean release file: {p.name}")

    lf = lf_p.read_text(encoding="utf-8")
    if re.search(r'(?m)^\s*path\s*=\s*"', lf):
        _fail("Local path dependency forbidden in published lakefile.toml")
    stale_org = "open-research-" + "library"
    if stale_org in lf:
        _fail("Stale legacy org URL in lakefile.toml")

    lm = json.loads(lm_p.read_text(encoding="utf-8"))
    org = cfg["github_org"]
    first_party_urls = 0
    for pkg in lm.get("packages", []):
        if pkg.get("type") != "git":
            _fail(f"Non-git package in lake-manifest.json: {pkg}")
        url = str(pkg.get("url", ""))
        if stale_org in url:
            _fail(f"Stale legacy org URL in lake-manifest.json: {url}")
        if f"github.com/{org}/" in url:
            first_party_urls += 1
            rev = str(pkg.get("rev", ""))
            if not re.fullmatch(r"[0-9a-f]{40}", rev):
                _fail(f"Invalid 40-hex commit rev for {pkg.get('name')}: {rev!r}")

    raw_pti = pti_p.read_text(encoding="utf-8")
    low = raw_pti.lower()
    for bad_tok in ("human" + "-authored", "human" + "_authored"):
        if bad_tok in low:
            _fail("Forbidden authorship label found in public_theorem_index.json")
    data = json.loads(raw_pti)
    if isinstance(data, dict):
        entries = data["entries"] if "entries" in data else data.get("declarations", data.get("theorems", []))
    else:
        entries = data
    req = (
        "authorship",
        "compiler_or_tactic_generation",
        "scientific_role",
        "mathematical_extent",
        "quantitative_non_vacuity",
        "package_ownership",
        "source_provenance",
    )
    for idx, ent in enumerate(entries):
        for k in req:
            if k not in ent:
                _fail(f"Missing B3 field {k} at public_theorem_index.json entry {idx}")
        if "stable_identity" not in ent and "stable_id" not in ent:
            _fail(f"Missing B3 stable_identity/stable_id at public_theorem_index.json entry {idx}")
        fqn = str(ent.get("public_fqn") or ent.get("name") or "")
        if ("._simp_" in fqn or "._proof_" in fqn or fqn.endswith(".congr_simp") or fqn.endswith(".ctorIdx")) and not bool(ent.get("is_compiler_auxiliary", False)):
            _fail(f"Compiler auxiliary {fqn} not marked is_compiler_auxiliary=true")

    toolchain = tc_p.read_text(encoding="utf-8").strip()
    print(
        "LAKE_PTI_OK",
        json.dumps(
            {
                "repo": cfg["repo"],
                "lean_root": cfg["lean_root"],
                "toolchain": toolchain,
                "first_party_lake_urls": first_party_urls,
                "pti_entries": len(entries),
            },
            sort_keys=True,
        ),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
