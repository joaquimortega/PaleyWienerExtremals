"""Flatten the modular project for standalone elaboration and Comparator."""
from pathlib import Path
import hashlib
import re

root = Path(__file__).resolve().parents[1]
imports = re.compile(r"^(?:public )?import (\S+)\n", re.MULTILINE)
anonymous_scope = re.compile(
    r"^(?:@\[expose\] )?(?:public )?(?:noncomputable )?section$", re.MULTILINE
)
anonymous_end = re.compile(r"^end$", re.MULTILINE)
seen = set()
contents = []


def visit(module):
    if module == "Mathlib" or module.startswith("Mathlib.") or module in seen:
        return
    seen.add(module)
    relative_path = module.replace(".", "/") + ".lean"
    path = root / relative_path
    source = path.read_text()
    for imported in imports.findall(source):
        visit(imported)
    if module == "PWExtremals":
        return
    intro, body = re.split(r"^module$", imports.sub("", source), maxsplit=1, flags=re.MULTILINE)
    digest = hashlib.sha256(source.encode()).hexdigest()
    part = f"Part{len(contents)}"
    # Reproduce the local caches of a fresh module. Reusing an auxiliary
    # lemma or matcher from another module changes the declaration DAG
    # seen by Comparator even when the new definition is definitionally equal.
    reset_auxiliary_caches = (
        "run_cmd Lean.modifyEnv fun env ↦\n"
        "  Lean.Meta.Match.matcherExt.setState (Lean.Meta.auxLemmasExt.setState env {}) {}"
    )
    parts = [
        f"/- {module}\n   SHA256 {digest} -/",
        f"section {part}",
        reset_auxiliary_caches,
        (intro + body).strip(),
    ]
    open_scopes = len(anonymous_scope.findall(body)) - len(anonymous_end.findall(body))
    if open_scopes < 0:
        raise ValueError(f"Mismatched anonymous sections in {module}")
    parts.extend(["end"] * open_scopes)
    parts.append(f"end {part}")
    contents.append("\n".join(parts))


visit("PWExtremals")
header = """module

public import Mathlib
meta import all Lean.Meta.Match.Match

/-!
# Paley–Wiener extremals via conformal maps

Generated from the modular development by `verification/assemble.py`.
It imports only Mathlib. The external inputs are explicit hypotheses; see the
implementation ledger `blueprint/STATUS.md`.
-/
"""
(root / "verification" / "PWExtremalsStandalone.lean").write_text(
    header + "\n" + "\n\n".join(contents) + "\n"
)
