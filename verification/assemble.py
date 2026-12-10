"""Flatten the modular project for standalone elaboration and Comparator."""
from pathlib import Path
import hashlib
import re

root = Path(__file__).resolve().parents[1]
imports = re.compile(r"^(?:public )?(?:meta )?import (?:all )?(\S+)\n", re.MULTILINE)
tauceti_root = root / ".lake" / "packages" / "TauCeti"
external = []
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
    is_tauceti = module == "TauCeti" or module.startswith("TauCeti.")
    path = (tauceti_root if is_tauceti else root) / relative_path
    if not path.is_file():
        # A module of another dependency of Mathlib or Tau Ceti (Batteries, Aesop, ...):
        # keep it as an import of the standalone file.
        external.append(module)
        return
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
    ]
    if is_tauceti:
        # Tau Ceti is compiled with Lean's default implicit-argument options; scope them to
        # its modules, as its own Lake library does.
        parts.append("set_option autoImplicit true\nset_option relaxedAutoImplicit true")
    parts.append((intro + body).strip())
    open_scopes = len(anonymous_scope.findall(body)) - len(anonymous_end.findall(body))
    if open_scopes < 0:
        raise ValueError(f"Mismatched anonymous sections in {module}")
    parts.extend(["end"] * open_scopes)
    parts.append(f"end {part}")
    contents.append("\n".join(parts))


visit("PWExtremals")
extra_imports = "".join(f"public import {m}\n" for m in sorted(set(external)))
header = """module

public import Mathlib
""" + extra_imports + """meta import all Lean.Meta.Match.Match

/-!
# Paley–Wiener extremals via conformal maps

Generated from the modular development by `verification/assemble.py`.
It imports only Mathlib (and the Mathlib dependencies it re-exports). The Tau Ceti modules used
by the development (release v4.36.0, Apache-2.0) are inlined, each in its own section. The
remaining literature inputs are explicit hypotheses; see `blueprint/STATUS.md`.
-/
"""
(root / "verification" / "PWExtremalsStandalone.lean").write_text(
    header + "\n" + "\n\n".join(contents) + "\n"
)
