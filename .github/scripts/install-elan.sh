#!/usr/bin/env bash
set -euo pipefail

# Both Lean CI jobs use x86_64 Ubuntu. Download the pinned release directly so
# transient GitHub release download errors can be retried by curl.
work_dir=$(mktemp -d)
trap 'rm -rf "$work_dir"' EXIT
curl --fail --silent --show-error --location \
    --retry 4 --retry-connrefused --retry-max-time 300 \
    --connect-timeout 20 --max-time 120 \
    --output "$work_dir/elan.tar.gz" \
    https://github.com/leanprover/elan/releases/download/v4.2.3/elan-x86_64-unknown-linux-gnu.tar.gz
tar -xzf "$work_dir/elan.tar.gz" -C "$work_dir"
"$work_dir/elan-init" -y --default-toolchain none --no-modify-path
