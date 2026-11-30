"""Compile this package's Lean sources afresh and audit their transitive axioms.

From a package with its Lake dependencies installed, run:
    python replay.py
A configured read-only cache with the same dependency lock may be supplied:
    python replay.py --dependency-cache /path/to/other/project/.lake/packages
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from graphlib import TopologicalSorter
from pathlib import Path

package = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument(
    "--dependency-cache", type=Path, default=package / ".lake" / "packages"
)
parser.add_argument(
    "--results",
    type=Path,
    help="new or empty directory for checked objects and evidence",
)
args = parser.parse_args()
cache = args.dependency_cache.resolve()
results = (
    args.results.resolve()
    if args.results
    else Path(tempfile.mkdtemp(prefix="aziz-mackenzie-lean-"))
)
if results.is_dir() and any(results.iterdir()):
    sys.exit(f"Replay requires an empty result directory: {results}")
results.mkdir(parents=True, exist_ok=True)
objects = results / "objects"
objects.mkdir()
logs = results / "logs"
logs.mkdir()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    path.write_text(
        json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )


def capture(*cmd):
    return subprocess.check_output(
        cmd, cwd=package, text=True, encoding="utf-8", errors="replace"
    ).strip()


def call(cmd):
    run = subprocess.run(
        cmd,
        cwd=package,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    return run.returncode, run.stdout


pinned = (package / "lean-toolchain").read_text().strip()
lean = Path(capture("elan", "which", "lean"))
version = capture(str(lean), "--version")
expected = pinned.rpartition(":v")[2]
if not expected or not re.search(r"\bversion " + re.escape(expected) + r"\b", version):
    sys.exit(f"Unexpected Lean version {version} for {pinned}")
lock = json.loads((package / "lake-manifest.json").read_text(encoding="utf-8"))
deps = {}
search = []
runtime = [str(lean.parent)]
for p in lock["packages"]:
    dep = cache / p["name"]
    actual = capture("git", "-C", str(dep), "rev-parse", "HEAD")
    if actual != p["rev"]:
        sys.exit(f"{p['name']} has revision {actual}; lock requires {p['rev']}")
    modified = capture(
        "git",
        "--no-optional-locks",
        "-C",
        str(dep),
        "diff",
        "--name-only",
        "HEAD",
        "--",
    )
    if modified:
        sys.exit(f"{p['name']} has local changes to tracked files")
    deps[p["name"]] = actual
    lib = dep / ".lake" / "build" / "lib" / "lean"
    if lib.is_dir():
        search.append(str(lib))
    for path in (dep / ".lake" / "build" / "bin", dep / ".lake" / "build" / "lib"):
        if path.is_dir():
            runtime.append(str(path))
if not (
    cache / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean"
).is_file():
    sys.exit(
        "Fetch the pinned mathlib cache with 'lake exe cache get', or build mathlib first."
    )
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join([str(objects), *search])
env["PATH"] = os.pathsep.join([*runtime, env.get("PATH", "")])
modules = {p.stem: p for p in sorted(package.glob("*.lean")) if p.stem != "Audit"}
math_modules = set(modules) - {"AMVerification"}
imports = re.compile(r"^[ \t]*(?:(?:public|meta|all)\s+)*import[ \t]+(\w+)", re.M)
edges = {
    n: {
        dep
        for dep in imports.findall(p.read_text(encoding="utf-8-sig"))
        if dep in modules
    }
    for n, p in modules.items()
}
if edges.get("AMVerification") != math_modules:
    sys.exit("Umbrella module differs from the list of mathematical source files")
source_hashes = {
    p.name: digest(p)
    for p in [
        *modules.values(),
        package / "Audit.lean",
        package / "lake-manifest.json",
        package / "lakefile.toml",
        package / "lean-toolchain",
        Path(__file__),
    ]
}
report = {
    "result": "in progress",
    "lean": version,
    "dependencies": deps,
    "method": "fresh project oleans, serial Lean elaboration with pinned dependency oleans, then Audit.lean",
    "source_sha256": source_hashes,
    "modules": {},
}
print(f"Results: {results}", flush=True)


def fail(message):
    report["result"] = "failed"
    report["error"] = message
    write_json(results / "verification.json", report)
    sys.exit(message)


start = time.monotonic()
for n in TopologicalSorter(edges).static_order():
    tick = time.monotonic()
    olean = objects / (n + ".olean")
    ilean = objects / (n + ".ilean")
    ret, out = call([str(lean), "-o", str(olean), "-i", str(ilean), str(modules[n])])
    (logs / (n + ".log")).write_text(out, encoding="utf-8")
    warnings = [line for line in out.splitlines() if re.search(r"\bwarning:", line)]
    report["modules"][n] = {
        "exit_code": ret,
        "warnings": warnings,
        "seconds": round(time.monotonic() - tick, 2),
    }
    print(f"{n}: {'PASS' if ret == 0 else 'FAIL'}", flush=True)
    if ret or not olean.is_file() or not ilean.is_file():
        print(out[-9000:])
        fail(f"Lean failed for {n}")
    report["modules"][n]["ilean_sha256"] = digest(ilean)
    if re.search(r"declaration uses '?sorry'?|uses .sorryAx.", out):
        fail(f"Proof placeholder in {n}")
ret, out = call([str(lean), str(package / "Audit.lean")])
(logs / "Audit.log").write_text(out, encoding="utf-8")
if ret:
    print(out[-9000:])
    fail("Lean axiom audit failed")
rows = [json.loads(line) for line in out.splitlines() if line.startswith("{")]
audit_modules = {r["module"]: r for r in rows if r["kind"] == "module"}
thms = [r for r in rows if r["kind"] == "theorem"]
summary = [r for r in rows if r["kind"] == "summary"]
if set(audit_modules) != math_modules or len(summary) != 1:
    fail("Axiom audit did not account for every source module")
if (
    any(r["kind"] == "failure" for r in rows)
    or summary[0]["failures"]
    or summary[0]["theorems"] != len(thms)
):
    fail("Axiom audit totals did not reconcile")
if not thms or any(set(r) != {"kind", "name", "module", "axioms"} for r in thms):
    fail("Unexpected theorem record in axiom audit")
rows_path = results / "audit.jsonl"
rows_path.write_text(
    "".join(json.dumps(r, sort_keys=True) + "\n" for r in rows), encoding="utf-8"
)
report.update(
    {
        "result": "passed",
        "elapsed_seconds": round(time.monotonic() - start, 2),
        "audit": summary[0],
        "axioms_seen_on_theorems": sorted({a for r in thms for a in r["axioms"]}),
        "audit_sha256": digest(rows_path),
    }
)
write_json(results / "verification.json", report)
print(json.dumps(report["audit"], sort_keys=True), flush=True)
