#!/bin/sh
# Compile the manuscript with Tectonic 0.17.0 and its default v33 bundle.
set -eu
cd "$(dirname "$0")/../manuscript"
mkdir -p ../build/paper
: "${SOURCE_DATE_EPOCH:=1796774400}"
export SOURCE_DATE_EPOCH
tectonic -X compile --untrusted --keep-logs --outdir ../build/paper "$@" paper.tex
cp ../build/paper/paper.pdf paper.pdf
