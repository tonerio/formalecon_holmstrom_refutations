#!/usr/bin/env bash
# Run the bundled checkers with a temporary configuration. Keep comparator.json portable.
set -euo pipefail
export LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
cd "$(dirname "$0")/.."
if [[ $# -ne 0 ]]; then echo "usage: $0" >&2; exit 2; fi
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config" "$(lean --print-prefix)" <<'PY'
import json
import sys
from pathlib import Path

target, prefix = map(Path, sys.argv[1:])
config = json.loads(Path("comparator.json").read_text())
assert set(config) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
# Lake 5 supplies num_threads=4 in the NanoDa config. Change only that field.
serial = """
import json, subprocess, sys, tempfile
with open(sys.argv[2]) as f:
    cfg = json.load(f)
cfg["num_threads"] = 1
with tempfile.NamedTemporaryFile(mode="w", suffix=".json") as out:
    json.dump(cfg, out)
    out.flush()
    sys.exit(subprocess.call([sys.argv[1], out.name]))
"""
config["external_kernels"] = {
    "con-ron": [str(prefix / "bin/con-ron"), "--verified", "--jobs=1"],
    "nanoda": [sys.executable, "-I", "-c", serial, str(prefix / "bin/nanoda_bin")],
}
target.write_text(json.dumps(config))
PY
lake comparator --config "$config"
