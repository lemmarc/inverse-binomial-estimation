# Reproduce the Lean proofs, manuscript and figure

Run the commands from the release root. Keep generated files in a disposable working copy because the verification and typesetting commands write build outputs and the initial setup can download several gigabytes.

Check the initial file inventory and hashes with `shasum -a 256 -c PUBLIC-MANIFEST.sha256` (or `sha256sum -c PUBLIC-MANIFEST.sha256` with GNU coreutils). The manifest is the sole unlisted file in an untouched export. Use a trusted local setup, or a VM with its own filesystem boundary if required. Acquire and inspect the pinned public inputs before attempting an offline reproduction.

## Lean and dependencies

The official Elan toolchain `leanprover/lean4:v4.36.0` provides Lean at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Lake `5.0.0-src+611c117`, and `leanexport`, `leanchecker`, and `lean4lean`. The Lean4Lean build uses the `lean4-bundle-4.35` tag of the `Kha/lean4lean` fork. The macOS arm64 toolchain binaries are identified by the recorded SHA-256 values. On another platform the script writes that platform's binary hashes to the build output. Use the bundled checkers with the NDJSON export. [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.36.0) · [Lean4Lean build pin](https://github.com/leanprover/lean4/blob/v4.36.0/src/CMakeLists.txt#L965-L980) · [Checker input formats](https://github.com/leanprover/lean4/issues/16679) · [macOS arm64 checker digests](evidence/checkers-macos-arm64.sha256)

The Lake lock records Mathlib v4.36.0 at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its eight transitive Git dependencies. Keep all three Lake files together and retain their pins during reproduction. The formal verification driver uses POSIX sh, Git and Python 3.9 or newer with its standard library. [Lean toolchain pin](lean-toolchain) · [Lake configuration](lakefile.toml) · [Lake lock](lake-manifest.json)

### Set up a clean workspace

With Elan, Git, a shell and Python already installed, use a disposable checkout or virtual machine for research code. Inspect the pinned dependency checkouts and Lake configurations before running their build or cache tools. Lake can materialize dependencies from the existing lock with `lake env true`. This setup requires network access. Existing pinned dependency directories and compiled caches can be reused to repeat the V4 local experiment.

```sh
elan toolchain install leanprover/lean4:v4.36.0
lake env true
```

For a clean standalone setup, download the relevant prebuilt dependencies from Mathlib's official cache. The module names below are taken from the Lean source imports. The environment assignment keeps download caches within the disposable workspace. [Mathlib cache documentation at the pin](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Cache/README.md)

```sh
export MATHLIB_CACHE_DIR="$PWD/.mathlib-cache"
awk '
  $1 == "import" && $2 ~ /^Mathlib\./ { print $2 }
  $1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ { print $3 }
' Lemmarc.lean Lemmarc/D001/*/*.lean | sort -u | xargs lake exe cache get
```

### Build and audit the frozen proof sources

```sh
sh scripts/verify.sh sources
sh scripts/verify.sh check
```

The first command verifies the frozen Lean source and Lake configuration digests. The second also checks the Lean version, the checker binaries, and the Git revisions and tracked-file status of all nine dependency checkouts. It builds the manuscript's Lean module roots and uses `#check` and `#print axioms` on each bundled target. It exits zero if the checks pass. Reports appear under `build/verification/`, including each bundle's generated `Inspect.lean` and the corresponding `Inspect.log`. Transitive proof axioms are restricted to `propext`, `Classical.choice` and `Quot.sound`. [Verification driver](scripts/verify.py) · [Proof-source digests](evidence/formal-sources.sha256)

Lake prints module-system compatibility advisories for inherited non-module sources. The local inspections pass `-DwarningAsError=true` and the Lean library configuration passes the same flag to source compilation. V5B.1 obtained the nine pinned Lake checkouts and 3,257 official Mathlib cache archives independently and completed the build and inspection with the populated cache. V5C keeps the verified source, target lists and drivers byte-identical. [Verification results](VERIFICATION.md)

### Export and replay the proof targets

```sh
for bundle in v32/primary v32/mendo v33a/strict v33bc/B v33bc/E v33bc/C \
  v34a/moments v34a/structure v34a/sharpness v34b/family v34b/actions
do
  sh scripts/verify.sh replay "$bundle" || exit 1
done
```

Each invocation builds and audits its named bundle, exports its ordered `targets.txt` declarations via `lake env leanexport`, and runs the standard Lean exported-kernel checker and independent Lean4Lean checker on the same generated `proof.ndjson`. The script requires a zero exit status and a positive acceptance report from each checker. It writes proof file size and declaration count to the transcript and creates the new `export.sha256`. The V5B.1 exports occupied 3,380,686,077 bytes in total, apart from the working toolchain, cache and build outputs. [Fresh comparison digests](evidence/v5/replay-digests.tsv)

For independent targeted inspection of the bundle after `check`, use the generated audit fixture.

```sh
lake env lean -DwarningAsError=true build/verification/v34b/actions/Inspect.lean
```

The archived combined V3.4B export occupied 316,948,423 bytes. Allow space for regenerated exports and preserve each new digest with its toolchain, commands and checker logs. The historical hashes identify the originally checked exports. The retained reports use archive-relative paths. Regenerated outputs use `build/verification/`. Export byte identity across environments has not been established. Use the replay command to generate exports from the staged source and fetch dependency caches separately. [Archive scope and results](VERIFICATION.md#archived-replay-results)

## Figure and manuscript

Use uv `0.13.13` with managed CPython `3.14.10` and the locked wheels, including Matplotlib `3.11.2`. Use Tectonic `0.17.0` with the official v33 resource bundle. V5B.1 recorded bundle ID `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`. The first successful build with public access primes every resource actually used by the manuscript, including font resources. A synthetic warm-up alone can leave resources missing. V5B.1's initial restricted compile exited 1 for `lmroman12-italic`. The public build fetched eight remaining resources, and a subsequent cached rebuild succeeded. [Python version](.python-version) · [Python lock](uv.lock) · [Figure source](manuscript/figures/mendo_plateau.py)

```sh
export UV_CACHE_DIR="$PWD/.uv-cache"
export TECTONIC_CACHE_DIR="$PWD/build/tectonic-cache"
export MPLCONFIGDIR="$PWD/build/matplotlib"
export SOURCE_DATE_EPOCH=1796774400 TZ=UTC LC_ALL=C
bundle=https://relay.fullyjustified.net/default_bundle_v33.tar
uv --no-config python install 3.14.10
uv --no-config sync --locked --managed-python --no-python-downloads --no-build
uv --no-config run --offline --no-sync python manuscript/figures/mendo_plateau.py
sh scripts/build-paper.sh --bundle "$bundle" --keep-intermediates
cp manuscript/paper.pdf build/paper-first.pdf
sh scripts/build-paper.sh --bundle "$bundle" --only-cached --keep-intermediates
cmp build/paper-first.pdf manuscript/paper.pdf
```

The figure uses a finite excess-risk sum evaluated by floating-point arithmetic. Its parameters and numerical conventions appear in the script and manuscript. V5B.1 reproduced the frozen V4 figure and V4 manuscript byte-for-byte and measured zero differing pixels on all 11 pages at 105 dpi and on the figure at 150 dpi. V5C regenerated the unchanged figure and built the revised manuscript twice using a populated Tectonic cache. For this revision, two separate offline builds using the locked Python packages and copies of the populated v33 cache produced identical manuscript bytes and reproduced the original figure. Compare the two regenerated PDFs with the entries for this version using the command below. The fixed epoch controls PDF metadata and carries no publication date. The Python project version identifies the frozen build environment independently of the research release version. Bitwise portability to other platform and font configurations remains untested. [Typesetting driver](scripts/build-paper.sh) · [Independent reproduction summary](evidence/v5/README.md)

The V5B.1 run used separate working directories for each lane and dedicated user, XDG, Python, Matplotlib and Tectonic state. Its uv sync added `--link-mode copy`. Its fontconfig file pointed at the managed environment's pinned Matplotlib `mpl-data/fonts/ttf` directory and a local fontconfig cache. The commands above give a standalone workflow. To match that audit configuration, use separate local state and set `FONTCONFIG_FILE` and `FONTCONFIG_PATH` to a configuration with those font and cache locations before running the figure and typesetting commands.

Check both rebuilt files from the package root with the original manifest still in place.

```sh
grep -E '  manuscript/(paper|figures/mendo-plateau)\.pdf$' PUBLIC-MANIFEST.sha256 | shasum -a 256 -c -
```
