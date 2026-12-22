#!/usr/bin/env python3
"""Project consistency checks. Lean and Comparator check the mathematics."""

import argparse
import json
import os
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
KERNELS = ("Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron", "Lean default")


def require(ok, message):
    if not ok:
        raise SystemExit("Check failed: " + message)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def signatures(source):
    # The final assignment starts at the end of a line in both modules.
    matches = re.findall(r"^(theorem (\w+)\b.*?) :=(?: by)?$", source, re.M | re.S)
    return [("NIPOrders." + name, " ".join(sig.split())) for sig, name in matches]


def project():
    config = json.loads(read("comparator.json"))
    names = config["theorem_names"]
    require(config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution",
            "unexpected entry modules")
    require(len(names) == len(set(names)) == 7 and config["definition_names"] == [],
            "expected seven distinct theorem targets")
    require(set(config["permitted_axioms"]) == STANDARD, "unexpected permitted axioms")
    aligned = re.findall(r'^ +lean: "([^"]+)"$', read("formalization.yaml"), re.M)
    require(aligned == names, "metadata and Comparator target names differ")

    challenge, solution = read("Challenge.lean"), read("Solution.lean")
    require(len(challenge.encode()) <= 100 * 1024 and len(challenge.splitlines()) <= 1000,
            "Challenge exceeds Palomar size limits")
    prefix = challenge.split("/-- Every unstable complete NIP theory", 1)[0]
    require(prefix + "end\nend NIPOrders\n" == read("NIPOrders/Statement.lean"),
            "shared definitions differ between the Challenge and the proof library")
    require(re.findall(r"^(?:public )?import (.+)$", challenge, re.M) ==
            ["Mathlib.Algebra.Order.Field.Rat", "Mathlib.ModelTheory.Definability",
             "Mathlib.ModelTheory.Satisfiability"],
            "unexpected Challenge import")
    require([name for name, _ in signatures(challenge)] == names,
            "Challenge declarations and configuration differ")
    require(signatures(challenge) == signatures(solution), "theorem statements differ")
    require(challenge.count("\n  sorry\n") == len(names), "unexpected Challenge holes")

    # A conservative scan for this repository's source conventions, not a Lean parser.
    files = []
    for directory, subdirs, entries in os.walk(ROOT):
        subdirs[:] = [name for name in subdirs if name not in {".git", ".lake"}]
        files.extend(Path(directory) / name for name in entries if name.endswith(".lean"))
    total = 0
    for path in files:
        rel = path.relative_to(ROOT)
        require(path.is_file() and not path.is_symlink(), f"invalid source {rel}")
        source = read(rel)
        lines = len(source.splitlines())
        total += lines
        require(source.startswith("module\n") and lines <= 10000, f"header or length of {rel}")
        if rel != Path("Challenge.lean"):
            body = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
            blocked = re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool)\b", body)
            require(blocked is None, f"unexpected proof placeholder or axiom in {rel}")
            require(not re.search(r"\bimport\s+Challenge\b", body), f"{rel} imports Challenge")
    packages = json.loads(read("lake-manifest.json"))["packages"]
    require(packages and all(p["type"] == "git" and re.fullmatch("[0-9a-f]{40}", p["rev"])
                             for p in packages), "expected pinned Git dependencies")
    print(f"{len(files)} Lean files, {total} lines, {len(packages)} pinned dependencies.")
    print(f"{len(names)} matching theorem statements and identical shared definitions.")
    return names, len(files) - 2  # Exclude Challenge and AxiomAudit.


def audit_axioms(path, names, module_count):
    expected = re.findall(r"^#print axioms (\S+)$", read("AxiomAudit.lean"), re.M)
    require(set(names) <= set(expected), "missing Comparator target in AxiomAudit")
    log = path.read_text(encoding="utf-8")
    sweep = re.search(r"Library audit passed for (\d+) modules and (\d+) exported declarations\.", log)
    require(sweep and int(sweep[1]) == module_count and int(sweep[2]) >= len(expected),
            "missing or incomplete module-wide axiom audit")
    print(sweep[0])
    rows = re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                      log)
    require(sorted(name for name, _ in rows) == sorted(expected), "incomplete axiom output")
    for name, axioms in rows:
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        require(used <= STANDARD, f"unexpected axiom for {name}: {sorted(used - STANDARD)}")
    print(f"All {len(rows)} axiom reports use only the standard axioms.")


def audit_comparator(path, names):
    log = path.read_text(encoding="utf-8")
    for module in ("Challenge", "Solution"):
        exports = re.findall(r"^Exporting #\[(.*)\] from " + module + r"$", log, re.M)
        require(len(exports) == 1 and set(names) <= set(exports[0].split(", ")),
                f"missing exports from {module}")
    for kernel in KERNELS:
        require(kernel + " kernel accepts the solution" in log.splitlines(),
                f"missing acceptance by {kernel}")
    require("Your solution is okay!" in log.splitlines(), "missing Comparator success")
    print(f"Comparator exported all {len(names)} targets and all {len(KERNELS)} kernels accepted.")
    if "Sandbox disabled" in log:
        print("Local run only. Comparator sandbox was disabled.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--axioms", type=Path, help="Lean output from AxiomAudit.lean")
    parser.add_argument("--comparator", type=Path, help="output from lake comparator --paranoid")
    args = parser.parse_args()
    targets, modules = project()
    if args.axioms:
        audit_axioms(args.axioms, targets, modules)
    if args.comparator:
        audit_comparator(args.comparator, targets)
