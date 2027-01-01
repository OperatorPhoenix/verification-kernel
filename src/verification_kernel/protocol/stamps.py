"""protocol/stamps.py — CODE-SCOPED engine stamps (the s27 stamp-scope amendment, Phoenix-directed).

The [159] three-stamp lesson banked repo-HEAD stamps (head + repo-wide dirty) into every stamped
run; the s27 amendment scopes the rule to what the run actually certifies: the two real hazards
are (a) a DIRTY tree at a stamp boundary (unprovable — uncommitted content isn't hashed) and
(b) commits touching atlas_tools/ CODE the run imports. Document/napkin/HANDOFF commits are
routine and were previously resolved by the manual [159] proof (`git diff A B -- atlas_tools/`
== 0 + ancestry). This module makes that proof NATIVE:

    engine_stamp(repo)        -> {head, dirty, code_tree, code_dirty}
                                 code_tree  = `git rev-parse HEAD:atlas_tools` (the code subtree
                                              hash — doc-only commits leave it FIXED)
                                 code_dirty = any uncommitted change under atlas_tools/
    stamps_equivalent(a, b)   -> True iff code_tree identical AND neither side code-dirty —
                                 the scorer-side mixed-stamp rule, keyed on CODE IDENTITY.

Scorers built on this accept doc-commit stamp drift natively (no --allow-stamps ceremony);
a code_tree change or a dirty code tree still refuses, exactly as before. NOTE: atlas_tools/docs/
lives INSIDE the subtree, so engine-doc commits still flip code_tree — deliberately conservative
(engine docs describe gates/capabilities; if this proves noisy the exclusion is a one-line
follow-up with its own gate cell).
"""
import subprocess


def _git(repo, *args):
    return subprocess.run(["git", "-C", repo, *args], capture_output=True, text=True).stdout.strip()


def engine_stamp(repo):
    """The code-scoped engine stamp: repo HEAD + repo-wide dirty (back-compatible) + the
    atlas_tools code-subtree hash + the code-scoped dirty flag."""
    head = _git(repo, "rev-parse", "HEAD")
    dirty = bool(_git(repo, "status", "--porcelain"))
    code_tree = _git(repo, "rev-parse", "HEAD:atlas_tools")
    code_dirty = bool(_git(repo, "status", "--porcelain", "--", "atlas_tools/"))
    return dict(head=head, dirty=dirty, code_tree=code_tree, code_dirty=code_dirty)


def stamps_equivalent(a, b):
    """The scorer-side mixed-stamp rule at the CODE grain: equivalent iff the code subtree hash
    is identical and neither stamp is code-dirty. A doc-only commit between stamps is equivalent
    BY CONSTRUCTION (code_tree fixed); any atlas_tools/ change or dirty code tree refuses."""
    if not a.get("code_tree") or not b.get("code_tree"):
        return False
    return (a["code_tree"] == b["code_tree"]
            and not a.get("code_dirty") and not b.get("code_dirty"))
