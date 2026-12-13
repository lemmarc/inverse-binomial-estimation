#!/bin/sh
# Use the bundled target lists and write outputs under build/verification.
set -eu
cd "$(dirname "$0")/.."
exec "${PYTHON:-python3}" scripts/verify.py "$@"
