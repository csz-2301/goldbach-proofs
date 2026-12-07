#!/usr/bin/env bash
# Build only from the reviewed Goldbach tree and the exact Leck Git object.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
repo=$(cd -- "$here/../../.." && pwd)
leck=$(realpath "$1")
dest=$(realpath -m "$2")
[[ ! -e $dest ]] || { echo "Choose a new bundle directory" >&2; exit 1; }
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
read -r revision lean_commit < <(python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); print(d["revision"],d["lean_commit"])' "$here/engine.json")
git -C "$leck" archive "$revision" | tar -x -C "$build"
cd "$build"
[[ $(lean --githash) == "$lean_commit" ]]
cp "$here/driver.rs" examples/goldbach_judge.rs
cargo build --locked --release --example goldbach_judge --bin leck
cp "$here/Policy.lean" lean/GoldbachPolicy.lean
# CheckLemma is also a standalone executable. Give its one executable entry a
# local name in this build, so both binaries use the exact same policy functions.
python3 - "$repo/lean/CheckLemma.lean" lean/GoldbachReference.lean <<'PY'
import pathlib, sys
src, out = map(pathlib.Path, sys.argv[1:])
entry = "unsafe def main (args : List String)"
s = src.read_text()
if s.count(entry) != 1:
    raise SystemExit("unexpected CheckLemma entry point")
out.write_text(s.replace(entry, "unsafe def goldbachReferenceMain (args : List String)"))
PY
cat >>lakefile.toml <<'TOML'

[[lean_lib]]
name = "GoldbachReference"

[[lean_exe]]
name = "goldbach-policy"
root = "GoldbachPolicy"
supportInterpreter = true
TOML
lake build goldbach-policy
mkdir "$build/bundle"
install -m 0555 "${CARGO_TARGET_DIR:-target}/release/examples/goldbach_judge" "$build/bundle/driver"
install -m 0555 "${CARGO_TARGET_DIR:-target}/release/leck" "$build/bundle/leck"
install -m 0555 .lake/build/bin/goldbach-policy "$build/bundle/policy"
install -m 0555 "$here/worker" "$build/bundle/worker"
python3 "$here/test_reduction.py" "$build/bundle/driver" "$build/bundle/policy"
python3 "$here/../leck_authority.py" seal "$repo" "$build/bundle"
mkdir -p "$(dirname -- "$dest")"
cp -R -- "$build/bundle" "$dest"
