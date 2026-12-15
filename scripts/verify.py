"""Verify the Lemmarc inverse-binomial proof package."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys


LEAN_REVISION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EVIDENCE = Path("evidence")
OUTPUT = Path("build/verification")
PINNED_BINARIES = ("lean", "leanexport", "leanchecker", "lean4lean")
BUNDLES = {
    name: EVIDENCE / name / "targets.txt"
    for name in (
        "v33a/strict",
        "v33bc/B",
        "v33bc/E",
        "v33bc/C",
        "v34a/moments",
        "v34a/structure",
        "v34a/sharpness",
        "v34b/family",
        "v34b/actions",
    )
}
BUNDLES.update({
    "v32/primary": EVIDENCE / "v32/primary-targets.txt",
    "v32/mendo": EVIDENCE / "v32/mendo-targets.txt",
})


def file_digest(path):
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def read_targets(bundle):
    module, *names = BUNDLES[bundle].read_text(encoding="utf-8").splitlines()
    return module, names


def run(args, path, err_path=None):
    print("+", shlex.join(str(arg) for arg in args), flush=True)
    with path.open("wb") as stream:
        if err_path is not None:
            with err_path.open("wb") as err_stream:
                result = subprocess.run(args, stdout=stream, stderr=err_stream)
        else:
            result = subprocess.run(args, stdout=stream, stderr=subprocess.STDOUT)
    print(f"exit {result.returncode} ({path})", flush=True)
    if result.returncode:
        # The export may be hundreds of megabytes. Read its stderr only.
        failure_path = err_path if err_path is not None else path
        with failure_path.open("rb") as failure:
            sys.stderr.buffer.write(failure.read(12000))
        result.check_returncode()


def verify_source_hashes(manifest):
    records = manifest.read_text(encoding="utf-8").splitlines()
    for record in records:
        expected, source = record.split(maxsplit=1)
        if file_digest(Path(source)) != expected:
            raise ValueError(f"Source checksum mismatch: {source}")
    print(f"Matched {len(records)} SHA-256 entries in {manifest}.")


def check_dependencies():
    toolchain = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.36.0," not in version or LEAN_REVISION not in version:
        raise ValueError(f"Unexpected Lean release: {version}")
    print(version)
    print(subprocess.check_output(["lake", "--version"], text=True).strip())
    binary_hashes = []
    for binary in PINNED_BINARIES:
        filename = Path("bin") / binary
        binary_hashes.append(f"{file_digest(toolchain / filename)}  {filename}")
    current_hashes = "\n".join(binary_hashes) + "\n"
    (OUTPUT / "checker-binaries.sha256").write_text(current_hashes, encoding="utf-8")
    if "arm64-apple-darwin" in version:
        archived_hashes = (EVIDENCE / "checkers-macos-arm64.sha256").read_text(encoding="utf-8")
        if archived_hashes != current_hashes:
            raise ValueError("The macOS arm64 checker binaries differ from the archived checksums.")
        print("Matched the four macOS arm64 checker binary hashes.")
    manifest = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
    for package in manifest["packages"]:
        location = Path(manifest["packagesDir"]) / package["name"]
        if not location.is_dir():
            raise ValueError(f"Dependency checkout missing: {location}. See REPRODUCE.md.")
        git = ["git", "-C", str(location)]
        root = Path(subprocess.check_output(git + ["rev-parse", "--show-toplevel"], text=True).strip())
        revision = subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip()
        if root.resolve() != location.resolve() or revision != package["rev"]:
            raise ValueError(f"Dependency revision mismatch: {package['name']}")
        modified = subprocess.check_output(git + ["status", "--porcelain", "-uno"], text=True)
        if modified:
            raise ValueError(f"Tracked dependency files are modified: {package['name']}")
        print(f"{package['name']} {revision}")


def audit_axioms(report, names):
    lines = report.read_text(encoding="utf-8").splitlines()
    observed = {}
    for line in lines:
        depends = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        independent = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
        if depends:
            observed[depends[1]] = set(depends[2].split(", "))
        if independent:
            observed[independent[1]] = set()
    for name in names:
        if name not in observed:
            raise ValueError(f"Missing axiom report for {name}")
        if unexpected := observed[name] - AXIOMS:
            raise ValueError(f"Unexpected axioms for {name}: {sorted(unexpected)}")
    print(f"Audited {len(names)} elaborated theorem types and transitive axiom reports.")


def inspect(bundle):
    module, names = read_targets(bundle)
    directory = OUTPUT / bundle
    directory.mkdir(parents=True, exist_ok=True)
    fixture = directory / "Inspect.lean"
    fixture.write_text(
        f"import {module}\n\n"
        + "".join(f"#check @{name}\n#print axioms {name}\n" for name in names),
        encoding="utf-8",
    )
    report = directory / "Inspect.log"
    run(["lake", "env", "lean", "-DwarningAsError=true", fixture], report)
    audit_axioms(report, names)


def replay(bundle):
    module, names = read_targets(bundle)
    directory = OUTPUT / bundle
    export = directory / "proof.ndjson"
    run(["lake", "env", "leanexport", module, "--", *names],
        export, directory / "export.stderr.log")
    standard = directory / "leanchecker.log"
    independent = directory / "lean4lean.log"
    run(["lake", "env", "leanchecker", "--from-export", export], standard)
    if "Lean default kernel accepts the solution" not in standard.read_text(encoding="utf-8"):
        raise ValueError("Standard kernel did not confirm acceptance.")
    run(["lake", "env", "lean4lean", "--import", export], independent)
    count = re.search(r"^checked [1-9][0-9]* declarations$", independent.read_text(encoding="utf-8"), re.M)
    if not count:
        raise ValueError("Lean4Lean did not report a positive declaration count.")
    print(count[0])
    (directory / "export.sha256").write_text(
        f"{file_digest(export)}  {export}\n", encoding="utf-8"
    )
    print(f"Export bytes: {export.stat().st_size}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    actions.add_parser("sources", help="compare the formal sources with their frozen digests")
    actions.add_parser("check", help="build the proof modules and audit every bundled target")
    replay_parser = actions.add_parser("replay", help="check and export one bundle, then replay it twice")
    replay_parser.add_argument("bundle", choices=BUNDLES)
    args = parser.parse_args()

    verify_source_hashes(EVIDENCE / "formal-sources.sha256")
    if args.action == "sources":
        return
    OUTPUT.mkdir(parents=True, exist_ok=True)
    check_dependencies()
    bundles = [args.bundle] if args.action == "replay" else list(BUNDLES)
    modules = dict.fromkeys("+" + read_targets(bundle)[0] for bundle in bundles)
    run(["lake", "--no-cache", "build", *modules], OUTPUT / "lake-build.log")
    for bundle in bundles:
        inspect(bundle)
    # Building the historical target modules already checks their imported proof chain.
    if args.action == "replay":
        replay(args.bundle)


if __name__ == "__main__":
    main()
