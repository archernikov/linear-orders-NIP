# Independent cuts and linear orders

A Lean 4 formalization of *Independent cuts and linear orders*.

**Theorem 1.1.** Every unstable NIP theory interprets an infinite linear order,
allowing parameters. More precisely, if an unstable set $X$ is definable
over $A$, there is a definable total preorder on all of $X$ with infinitely
many classes. One needs only $A$ and finitely many points of $X$.

[Read the independent statements](Challenge.lean) · [Read the proofs](Solution.lean) ·
[Follow the mathematics](PROOF-GUIDE.md) · [Reproduce the checks](VERIFICATION.md)

## What is proved

The seven declarations below are in the namespace `NIPOrders`.
[Comparator](comparator.json) compares each declaration with its independent
statement. The sole uses of `sorry` are the seven deliberate proof holes in
[Challenge.lean](Challenge.lean). The solution and proof library contain none.

| Declaration | Mathematical content |
| --- | --- |
| [`unstable_nip_interprets_order`](Solution.lean#L27) | In a model of an unstable complete NIP theory, a definable domain carries a definable total preorder with an infinite strict chain. Both definitions use a common finite parameter set. |
| [`unstable_definable_set_has_order`](Solution.lean#L36) | In a countably saturated model, the preorder is on the entire given unstable definable set. Its extra parameters are coordinates of finitely many tuples from that set. |
| [`unstable_quotient_has_order`](Solution.lean#L48) | For a definable quotient, the extra parameters are points of that quotient. One formula works for every choice of representatives. |
| [`unstable_quotient_over_imaginaries`](Solution.lean#L59) | The same uniformity holds over all representatives of the original imaginary parameters. |
| [`unstable_nip_ordered_quotient`](Solution.lean#L70) | The quotient by mutual comparison is an infinite linearly ordered type. Equality and comparison both pull back to definable relations. |
| [`unstable_nip_parameter_free_order`](Solution.lean#L83) | One parameter-free formula defines a strict partial order with stable incomparability in every model. It has an infinite chain in some model. |
| [`unstable_trace_inclusion`](Solution.lean#L95) | If every pair of entries admits all four directions, a positive integer $d$ below the VC dimension gives $d+1$ independent rational cuts. Trace inclusion on a definable rectangle has the order property, is an intersection of $d$ nested factors and has breadth at most $d$. Its negation admits no induced matching of size $d+1$. |

The last theorem concerns **a fixed binary relation**. The four-direction
hypothesis is local to that theorem. The interpretation and preorder
theorems require only their displayed model-theoretic hypotheses.

The [proof guide](PROOF-GUIDE.md) explains the interpretation of saturation,
instability, NIP and imaginaries. It also locates the sharp direction count,
weak orthogonality and the first failure at $d+2$ in the binary reduct.
The proof establishes the product argument needed here directly, without
assuming a domination theorem.

## Build and check

Install [Elan](https://github.com/leanprover/elan) and Git. From this directory run

```sh
lake exe cache get
lake build
```

The manifest pins Mathlib and its dependencies. The cache step is optional.
The default build includes the proof library and `Solution`. To use the
proved public theorems in Lean, write `import Solution`. Use
`import NIPOrders` for the supporting library. The two entry modules
`Challenge` and `Solution` have declarations with identical names and
belong in separate Lean runs.

For the full local check on Linux with Comparator's sandbox available, run

```sh
scripts/verify.sh
```

This additionally requires Bash and Python 3.9 or later. See the
[verification record](VERIFICATION.md) for the commands, raw reports and
the limitations of the macOS check.

## Provenance and submission

**Formalization author and responsible maintainer** — Artem Chernikov.
The [metadata](formalization.yaml) records the source digest, earlier work,
AI assistance, scope and review status. Codex wrote and checked the Lean
development in collaboration with the requester. Independent human review
has yet to be recorded. The project uses the [Apache 2.0 license](LICENSE).
[NOTICE](NOTICE) gives the provenance of the ultrapower construction.

This is a local source package. For a registry submission, publish the
contents of this directory at a public GitHub commit and use its full
40-character SHA in the [Palomar form](https://submit.palomar-registry.org/).
With this folder as repository root, the project and file paths use the
defaults. See [Palomar's submission guide](https://palomar-registry.org/how-to-submit)
for the submission and review process.
