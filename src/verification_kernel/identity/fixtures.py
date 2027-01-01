"""identity/fixtures.py — planted temp-repos + poisoned/benign records for --identity-check.

The house discipline (napkin 20c): a gate that plants the benign case cannot catch the bug — plant the
ADVERSARY. Each poisoned record below is the exact case FM §5 item 9/10 or napkin 4/10/31/7e names; each
is paired in the gate with a benign twin so an always-pass check fails the adversary and an always-refuse
check fails the twin.
"""
import os
import subprocess

from .record import IdentityRecord, InvariantSummary, NumericalEnvironment, PrecisionContext


# ── throwaway git repos (the --protocol-check cell-30 pattern, generalized) ────────────────────────
def _git(td, *args):
    subprocess.run(["git", "-C", td, *args], capture_output=True, text=True, check=True)


def init_repo(td):
    """A throwaway repo with an atlas_tools/ code subtree + a doc, one base commit."""
    _git(td, "init", "-q")
    _git(td, "config", "user.email", "gate@atlas")
    _git(td, "config", "user.name", "gate")
    os.makedirs(os.path.join(td, "atlas_tools"))
    with open(os.path.join(td, "atlas_tools", "mod.py"), "w") as f:
        f.write("x = 1\n")
    with open(os.path.join(td, "NOTES.md"), "w") as f:
        f.write("doc\n")
    _git(td, "add", "-A")
    _git(td, "commit", "-qm", "base")


def write(td, relpath, text):
    with open(os.path.join(td, relpath), "w") as f:
        f.write(text)


def commit_all(td, msg):
    _git(td, "add", "-A")
    _git(td, "commit", "-qm", msg)


# ── record builders ────────────────────────────────────────────────────────────────────────────────
def _env(omp=None, mkl=None, torch="2.3.0"):
    return NumericalEnvironment(python="3.11.0", torch=torch, numpy="1.26.0", transformers=None,
                                platform="test", device="cpu", omp_num_threads=omp, mkl_num_threads=mkl)


def base_record(**over):
    """A clean, fully-bound READ-grade record — the benign baseline (compile_coverage -> ok=True)."""
    d = dict(
        repo_head="a" * 40, repo_dirty=False, code_tree="b" * 40, code_dirty=False,
        numerical_env=_env(), precision=PrecisionContext("fp32", "fp64", None, "eager"),
        bindings={"model_id": "BOUND", "weights_sha256": "BOUND", "precision": "BOUND", "threads": "BOUND"},
        model_id="gpt2", weights_sha256="c" * 64, revision="main", grade="read",
    )
    d.update(over)
    return IdentityRecord(**d)


# (cell 3) conflated raw-dict serializations — the SEPARATE-fields discipline (item 9)
def conflated_repo_dict():
    return {"commit": "abc123", "stored_dtype": "fp32", "read_dtype": "fp64"}          # repo/source merged


def conflated_dtype_dict():
    return {"repo_head": "a", "code_tree": "b", "dtype": "bf16"}                         # stored/read merged


# (cell 4) value-closed but identity-open — an UNBOUND consumer (FM.245 / FM.477); `consumer` is a member
def unbound_consumer_record():
    b = {"model_id": "BOUND", "weights_sha256": "BOUND", "precision": "BOUND", "threads": "BOUND",
         "consumer": "UNBOUND"}
    return base_record(identity_binding={"consumer": "eval"}, bindings=b)


def bound_consumer_record():
    b = {"model_id": "BOUND", "weights_sha256": "BOUND", "precision": "BOUND", "threads": "BOUND",
         "consumer": "BOUND"}
    return base_record(identity_binding={"consumer": "eval"}, bindings=b)


# (cell 5) dtype / kernel drift (§62 / E49)
def dtype_drift_recorded():
    return base_record(precision=PrecisionContext("bf16", "fp64", None, "eager"))        # BOUND drift -> PASS


def dtype_drift_unrecorded():
    b = {"model_id": "BOUND", "weights_sha256": "BOUND", "precision": "UNBOUND", "threads": "BOUND"}
    return base_record(precision=PrecisionContext("bf16", "fp64", None, "eager"), bindings=b)


def deployed_on_read_record():
    return base_record(precision=PrecisionContext("fp32", "fp64", "bf16", "eager"), grade="read")


# (cell 6) thread-config drift (napkin 4) — trained refuses, read passes
def trained_prior():
    return base_record(grade="trained", numerical_env=_env(omp=1, mkl=1))


def trained_drifted():
    return base_record(grade="trained", numerical_env=_env(omp=8, mkl=8))


def read_prior():
    return base_record(grade="read", numerical_env=_env(omp=1, mkl=1))


def read_drifted():
    return base_record(grade="read", numerical_env=_env(omp=8, mkl=8))


# (cell 8) byte-tie vs cross-path tolerance contract (napkin 10)
def zero_tol_cross_path():
    return base_record(invariants=(InvariantSummary("spectrum", "spectral", (1.0, 2.0), 0.0, False),))


def zero_tol_byte_identical():
    return base_record(invariants=(InvariantSummary("spectrum", "spectral", (1.0, 2.0), 0.0, True),))


# (cell 10) historical-green pinning (item 10)
def historical_green_unpinned():
    return base_record(model_id=None, weights_sha256=None,
                       bindings={"precision": "BOUND", "threads": "BOUND"}, recorded_result="green")


def historical_green_pinned():
    return base_record(recorded_result="green", weights_sha256="c" * 64,
                       identity_binding={"artifact": "d" * 64})


# (cell 11) model-name-without-hash (§62.1)
def name_without_hash():
    b = {"model_id": "UNBOUND", "weights_sha256": "UNBOUND", "precision": "BOUND", "threads": "BOUND"}
    return base_record(model_id="gpt2", weights_sha256=None, bindings=b)


# (cell 12) spectral three-equivalence (napkin 31) — same code_tree, different env, equal invariants
def invariants_env_a():
    return base_record(numerical_env=_env(omp=1), invariants=(
        InvariantSummary("spectrum", "spectral", (1.000000000, 2.000000000), 1e-6, False),))


def invariants_env_b():
    return base_record(numerical_env=_env(omp=8), invariants=(
        InvariantSummary("spectrum", "spectral", (1.000000001, 1.999999999), 1e-6, False),))


# (cell 14) identity-family vocabulary + schema agreement (FM.767's nine members; "fm767-1")
def valid_reference_member():
    b = {"model_id": "BOUND", "weights_sha256": "BOUND", "precision": "BOUND", "threads": "BOUND",
         "reference": "BOUND"}
    return base_record(identity_binding={"reference": "referent-prog-hash"}, bindings=b)   # `reference` IS a member


def unknown_member_controller():
    b = {"model_id": "BOUND", "weights_sha256": "BOUND", "precision": "BOUND", "threads": "BOUND",
         "controller": "BOUND"}
    return base_record(identity_binding={"controller": "ctrl"}, bindings=b)                # `controller` is NOT a member


def schema_version_mismatch():
    return base_record(identity_schema_version="wrong-1")
