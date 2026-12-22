# Verification record

All seven theorems in [Solution.lean](Solution.lean) passed local comparison
with [Challenge.lean](Challenge.lean). The remaining registry step is an
independent check of a public GitHub commit. This package has not been
submitted or registered.

## Environment and scope

| Item | Local result |
| --- | --- |
| Lean | 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64 macOS |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679`, tag `v4.35.0` |
| Project build | 67 Lean files and 21,296 physical lines. All modules compiled. |
| Challenge | 278 lines and 15,175 bytes. The seven deliberate `sorry` declarations account for all the build warnings. |
| Solution | No proof placeholders, new axioms or native decision procedures. |
| [Axiom reports](verification/axioms.txt) | 88 named declarations and a scan of 2,522 exported declarations from all 65 proof modules. The permitted set is `propext`, `Classical.choice` and `Quot.sound`. |
| [Comparator transcript](verification/comparator.txt) | Both exports include all seven theorem names. Lean paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default accepted the solution. |
| [Package consistency](verification/consistency.txt) | Identical shared definitions and matching theorem signatures. The configuration and metadata list the same seven targets. |

**Sandbox limitation.** The local Mac lacks the Linux sandbox used by
Comparator. The local run used the explicit `--inadvisably-no-sandbox`
option. The [unmodified transcript](verification/comparator.txt) includes
Comparator's warning. This run checks the proof terms on a trusted local
checkout. Registry verification has its own isolation and source checks.

## Reproduction

From a fresh copy with Elan, Git, Bash and Python 3.9 or later, the
recommended Linux check is

```sh
lake exe cache get
scripts/verify.sh
```

The first command can be omitted to build Mathlib from its sources.
The script reads the committed [manifest](lake-manifest.json), leaves
the selected revisions in place and writes fresh logs to
`.lake/verification/`. The checked package excludes that directory.
The local tests used existing checkouts and a build cache of the pinned
dependencies. Project modules were rebuilt from source.

To inspect the individual stages, run

```sh
python3 scripts/check.py
lake build Challenge Solution NIPOrders AxiomAudit
lake env lean AxiomAudit.lean
lake comparator --paranoid
```

The local macOS diagnostic command for a trusted checkout is
`scripts/verify.sh --inadvisably-no-sandbox`. With no flag the script
keeps Comparator's sandbox enabled. To check the recorded reports
without compiling Lean, run

```sh
python3 scripts/check.py --axioms verification/axioms.txt --comparator verification/comparator.txt
```

[The Python checks](scripts/check.py) detect mismatches in project files
and output. The proof checks are performed by Lean and Comparator.
[AxiomAudit.lean](AxiomAudit.lean) imports the library and Solution,
prints named axiom dependencies and calls Lean's `collectAxioms` on each
exported declaration of the local proof modules. The Challenge is checked
in a separate environment.

## Registry preparation

The [submission checks](verification/submission-checks.txt) used selected
utilities from [PalomarSubmission at the recorded revision](https://github.com/PalomarRegistry/PalomarSubmission/tree/e54accd4d2753bddebc7a485cad6f6ca73ec6df5).
They cover the Lean source rules, toolchain, Comparator configuration,
metadata contract, v0.4 JSON Schema, license file, manuscript digest,
and pinned dependency checkouts. All nine Git checkouts matched the
manifest and had clean tracked files.

The [import audit](verification/imports.txt) checked the module headers
with Lean's parser and followed the Challenge imports recursively.
The 2,669 source files belonged to the installed Lean toolchain and
the local Mathlib dependency closure. The Mathlib tag and nested pins
were checked locally. Canonical remote provenance, the public commit
and the hosted verification remain for the registry.

See the [submission guide](https://palomar-registry.org/how-to-submit)
for the public snapshot and authorization requirements.
