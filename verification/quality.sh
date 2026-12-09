#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
checks=verification/tauceti
mapfile -t modules < <(find PWExtremals -name '*.lean' -print | sort)

lake build
python3 "$checks/check_source_options.py" "${modules[@]}"
lake env lean --run "$checks/HeaderStyle.lean" "${modules[@]}"
if [[ -n "${MATHLIB_LINT_STYLE_BIN:-}" ]]; then
  lake env "$MATHLIB_LINT_STYLE_BIN" PWExtremals
else
  lake exe lint-style PWExtremals
fi
lake env lean --run "$checks/EnvLint.lean"
lake env lean --run "$checks/ModuleSystem.lean"
lake env lean --run "$checks/Axioms.lean"

scratch=$(mktemp -d)
trap 'find "$scratch" -depth -delete' EXIT
cp -r PWExtremals "$scratch/TauCeti"
find "$scratch/TauCeti" -name '*.lean' -exec sed -i \
    -e 's/^namespace PWExtremals\>/namespace TauCeti/' \
    -e 's/^end PWExtremals\>/end TauCeti/' {} +
: > "$scratch/baseline"
python3 "$checks/lean_source.py" --source-root "$scratch/TauCeti" --baseline "$scratch/baseline"
