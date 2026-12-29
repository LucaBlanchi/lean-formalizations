#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
command -v bwrap >/dev/null || { echo "Install bubblewrap on Linux first." >&2; exit 1; }
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config" "$(lean --print-prefix)" <<'PY'
import json, sys
from pathlib import Path
config = json.loads(Path("comparator.json").read_text())
prefix = Path(sys.argv[2]) / "bin"
config["external_kernels"] = {
    "nanoda": [str(prefix / "nanoda_bin")],
    "con-ron": [str(prefix / "con-ron")],
}
Path(sys.argv[1]).write_text(json.dumps(config))
PY
lake comparator --config "$config"
