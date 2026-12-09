"""Check the modular and standalone results using exports of the local build."""

import json
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Primitive declarations requested by Lake Comparator in Lean 4.36.0.
KERNEL_DECLARATIONS = """
Quot Quot.mk Quot.lift Quot.ind
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
optParam autoParam semiOutParam outParam
""".split()


def run(command, **kwargs):
    subprocess.run(command, cwd=ROOT, check=True, **kwargs)


def main():
    config = json.loads((ROOT / "comparator.json").read_text())
    names = KERNEL_DECLARATIONS + config["theorem_names"] + config["permitted_axioms"]
    roles = ("challenge", "solution")
    modules = {role: config[f"{role}_module"] for role in roles}
    run(["python3", "verification/assemble.py"])
    run(["lake", "build", *modules.values()])
    with tempfile.TemporaryDirectory(prefix="pwextremals-comparator-") as directory:
        paths = {role: Path(directory) / f"{role}.ndjson" for role in roles}
        for role in roles:
            print(f"Exporting {modules[role]}", flush=True)
            with paths[role].open("wb") as output:
                run(["lake", "env", "leanexport", modules[role], "--", *names], stdout=output)
        run([
            "lake", "comparator",
            "--challenge-from-export", str(paths["challenge"]),
            "--solution-from-export", str(paths["solution"]),
        ])


if __name__ == "__main__":
    main()
