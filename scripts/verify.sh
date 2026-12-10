#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
mkdir -p .lake/release-verification
logs=$(mktemp -d .lake/release-verification/run.XXXXXX)
trap 'status=$?; printf "overall\t%s\n" "$status" >> "$logs/status.tsv"' EXIT
python3 verification/check.py
set -o pipefail
lake build 2>&1 | tee "$logs/build.log"
# Use the isolated Comparator entry point for the compiled solution and exact types.
bash scripts/verify-comparator.sh
