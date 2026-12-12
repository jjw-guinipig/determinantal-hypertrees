#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

fetch_cache=false
if [[ $# -eq 1 && $1 == --fetch-cache ]]; then
  fetch_cache=true
elif [[ $# -gt 0 ]]; then
  echo "Usage: bash verify.sh [--fetch-cache]" >&2
  exit 2
fi

if [[ -n ${PYTHON:-} ]]; then
  python_cmd=("$PYTHON")
elif python3 -E -c 'import sys; sys.exit(sys.version_info < (3, 9))' >/dev/null 2>&1; then
  python_cmd=(python3)
elif python -E -c 'import sys; sys.exit(sys.version_info < (3, 9))' >/dev/null 2>&1; then
  python_cmd=(python)
else
  echo "Python 3.9 or newer is required for the finite regression checks." >&2
  exit 2
fi
if ! "${python_cmd[@]}" -E -c 'import sys; sys.exit(sys.version_info < (3, 9))'; then
  echo "PYTHON must point to a Python 3.9 or newer executable." >&2
  exit 2
fi

if "$fetch_cache"; then
  # Fetch the imported mathlib modules and their transitive dependencies.
  find Hypertrees -name '*.lean' -exec sed -nE 's/^(public )?import (Mathlib\.[^[:space:]]+).*$/\2/p' {} + |
    sort -u |
    xargs lake exe cache get
fi

lake build
lake env lean Audit.lean
lake env lean verification/ManuscriptClaims.lean
lake env lean verification/GraphonRoute.lean
lake env lean verification/GraphonCutRoute.lean
lake env lean examples/OneTriangle.lean
for check in check_bicyclic check_manuscript check_relabel check_revision; do
  printf '\nRunning %s.py\n' "$check"
  "${python_cmd[@]}" -E "verification/$check.py"
done
printf "\nAll manuscript checks passed.\n"
printf "\nOne-triangle example passed.\n"
printf "All four Python regression checks passed.\n"
