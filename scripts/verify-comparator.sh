#!/usr/bin/env bash
set -euo pipefail

repo=$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repo"
[[ $(uname -m) == x86_64 && $(id -u) != 0 ]] || { echo 'Use a non-root x86_64 Linux account.' >&2; exit 2; }
python3 verification/check.py
case "${1:-}" in "") ;; --independent) export COMPARATOR_WITH_NANODA=1 ;; *) exit 2 ;; esac
lean_prefix=$(realpath "$(lake env lean --print-prefix)")
lean_commit=797c613eb9b6d4ec95db23e3e00af9ac6657f24b
[[ $("$lean_prefix/bin/lean" --githash) == "$lean_commit" ]]
export PATH="$lean_prefix/bin:$PATH"
export XDG_CACHE_HOME="${XDG_CACHE_HOME:-$repo/.lake/comparator-cache}"
export USE_FRO_CACHE=1
mkdir -p "$repo/.lake/release-verification"
logs=$(mktemp -d "$repo/.lake/release-verification/comparator.XXXXXXXX")
exec > >(tee "$logs/check.log") 2>&1
printf 'Command: %s\n' "scripts/verify-comparator.sh ${1:-}"
work=$(mktemp -d "${COMPARATOR_WORK_ROOT:-$repo/.lake}/comparator.XXXXXXXX")
trap 'status=$?; printf "overall\t%s\n" "$status" >> "$logs/status.tsv"; rm -rf -- "$work"' EXIT
mkdir -p "$work/project/.lake" "$work/bin"

revision=$(python3 -c 'import json; print(json.load(open("verification/source.json"))["mathematical_source_sha256"])')
printf 'Checked project commit: %s\n' "$revision"
lean --version
python3 - "$work/project" <<'COPY'
import pathlib, shutil, sys
root=pathlib.Path.cwd()
for line in (root/"verification/files.sha256").read_text().splitlines():
    _, name=line.split("  ",1)
    dest=pathlib.Path(sys.argv[1])/name
    dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(root/name,dest)
shutil.copy2(root/"verification/files.sha256",pathlib.Path(sys.argv[1])/"verification/files.sha256")
COPY
cat >> "$work/project/lakefile.toml" <<'LAKE'

[[lean_lib]]
name = "comparators"
globs = ["comparators.+"]
LAKE

# Only reuse dependency objects. Never seed Challenge, Solution, or the project's build output.
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean ]]; then
  lake exe cache get
fi
cp -a --reflink=auto .lake/packages "$work/project/.lake/"
python3 - "$work/project" <<'PY'
import json, pathlib, subprocess, sys
root = pathlib.Path(sys.argv[1])
for package in json.loads((root / 'lake-manifest.json').read_text())['packages']:
    folder = root / '.lake/packages' / package['name']
    def git(*args):
        return subprocess.check_output(['git', '-C', str(folder), *args], text=True).strip()
    assert git('rev-parse', 'HEAD') == package['rev'], package['name']
    assert not git('status', '--porcelain', '--untracked-files=no'), package['name']
    print(package['name'], package['rev'])
PY

comparator=97ef939c9fe3f8abf93e4adb654517476da7a66f
git clone --quiet --branch pre-v25 --single-branch https://github.com/leanprover/comparator.git "$work/upstream"
git -C "$work/upstream" checkout --quiet --detach "$comparator"
printf 'Comparator commit: %s\n' "$comparator"
# Landrun 0.2 consumes the first --. Put one at the command boundary so
# lean4export still receives its import/declaration separator.
git -C "$work/upstream" apply "$repo/comparators/landrun-argument-boundary.patch"
(
  cd "$work/upstream"
  [[ $(cat lean-toolchain) == 'leanprover/lean4:v4.24.0' ]]
  lake build comparator lean4export lean4checker
  cp .lake/build/bin/comparator "$work/bin/"
  for tool in lean4export lean4checker; do
    git -C ".lake/packages/$tool" rev-parse HEAD
    cp ".lake/packages/$tool/.lake/build/bin/$tool" "$work/bin/"
  done
)
curl -fLsS --retry 3 https://github.com/Zouuup/landrun/releases/download/v0.2.0/landrun-linux-amd64 -o "$work/bin/landrun"
(cd "$work/bin"; sha256sum -c <<< '2738aa171a83246d98a24ef8afa756512b1f013b6ca7dcc95313276f8d41a8d6  landrun')
chmod +x "$work/bin/landrun"

with_nanoda=${COMPARATOR_WITH_NANODA:-0}
if [[ $with_nanoda == 1 ]]; then
  nanoda=7aa17cf6d5aca6a298db935f5a317076db2d1e25
  git clone --quiet --branch master --single-branch https://github.com/ammkrn/nanoda_lib.git "$work/nanoda"
  git -C "$work/nanoda" checkout --quiet --detach "$nanoda"
  printf 'Nanoda commit: %s\n' "$nanoda"
  docker run --rm --user "$(id -u):$(id -g)" --cap-drop ALL --security-opt no-new-privileges \
    --mount "type=bind,src=$work/nanoda,dst=/source" \
    --mount type=bind,src=/etc/ssl/certs/ca-certificates.crt,dst=/host-ca.crt,readonly \
    -e CARGO_HOME=/tmp/cargo -e CARGO_HTTP_CAINFO=/host-ca.crt \
    -w /source rust@sha256:c1e5f19e773b7878c3f7a805dd00a495e747acbdc76fb2337a4ebf0418896b33 \
    cargo build --release --locked
  cp "$work/nanoda/target/release/nanoda_bin" "$work/bin/"
fi

image=$(docker build --quiet - < comparators/Dockerfile)
printf 'Sandbox image: %s\n' "$image"
# The container is the outer sandbox even on hosts whose kernel lacks Landlock.
# Mount no credentials, daemon socket, or repository metadata. Only .lake and tmpfs are writable.
docker run --rm --network none --read-only --cap-drop ALL --security-opt no-new-privileges \
  --user "$(id -u):$(id -g)" --tmpfs /tmp:rw,exec,nosuid,nodev \
  --mount "type=bind,src=$lean_prefix,dst=/lean,readonly" \
  --mount "type=bind,src=$work/bin,dst=/checking-tools,readonly" \
  --mount "type=bind,src=$work/project,dst=/project,readonly" \
  --mount "type=bind,src=$work/project/.lake,dst=/project/.lake" \
  -e PATH=/lean/bin:/checking-tools:/usr/bin:/bin -e HOME=/tmp -e CHECK_NANODA="$with_nanoda" -w /project "$image" \
  bash -euc '
    config=comparators/comparator.json
    if [[ $CHECK_NANODA == 1 ]]; then
      config=/tmp/comparator-nanoda.json
      sed "s/\"enable_nanoda\": false/\"enable_nanoda\": true/" comparators/comparator.json > "$config"
    fi
    timeout 1800 lake env comparator "$config"
    timeout 600 lake env lean4checker comparators.Solution
    timeout 600 lake env lean verification/Check.lean
    timeout 1800 lake build
  '
