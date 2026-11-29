# Two mixed van der Waerden numbers

**Proofs of Conjectures 4.1 and 4.2 of Maran, Reddy, Sharma and Tripathi**  
**Hrishikesh Huilgolkar** · Working paper, version 1.0.1, 30 November 2026 (Bangkok).

How many marks does it take to touch every group of equally spaced numbers on a board? For example, six marks suffice to touch every group of five on the board from 1 to 22. On the board from 1 to 23, any six marks miss a group. In 2018, Maran, Reddy, Sharma and Tripathi predicted exactly where this change happens in two infinite families. This release gives proofs of both predictions. [Original paper, §4](https://doi.org/10.1216/RMJ-2018-48-3-885) · [Read the full paper from this release](paper/mixed-van-der-waerden.pdf)

| Conjecture | Group length | Available marks | First impossible board | Evidence |
|---|---:|---:|---:|---|
| 4.1, for odd primes $p$ with $p+2$ composite | $p+2$ | $p+1$ | $p(p+1)+3$ | [Argument and checks](conjecture-4-1/README.md) |
| 4.2, for primes $p>3$ | $p$ | $p+1$ | $p(p-1)+3$ | [Argument and checks](conjecture-4-2/README.md) |

## What was checked

The two Lean files prove the exact first impossible board, including a working arrangement on the preceding board. The formal proofs cover all eligible primes from 53 onward for 4.1 and from 41 onward for 4.2. The remaining primes are covered by the original paper's small examples, independent exhaustive checks, and finite certificates. **HBreitkreutz** supplied composite-length certificates and **Deldor14** supplied prime-length certificates. Each conjecture's folder explains how to repeat its checks. The public release is a working paper for independent review. [Contributions, prior work and parallel work](CREDITS.md)

## Reproduce the Lean results

With [Elan](https://github.com/leanprover/elan) installed, run the following from this repository's root. Lake uses the supplied Lean 4.33.1 toolchain and the pinned Mathlib revision.

```sh
lake update
lake exe cache get
lake env lean conjecture-4-1/CompositeMarking.lean
lake env lean conjecture-4-2/PrimeMarking.lean
```

Each file prints the axioms of its final theorem, `Maran41.first_impossible` or `Maran42.first_impossible`. Both report `propext`, `Classical.choice` and `Quot.sound`.

The release copies prefix three unused argument names with an underscore to silence compiler warnings. This accounts for the difference from the source hashes in the original board notes. Both release copies were checked again.

## Citation

Huilgolkar, Hrishikesh (2026). *Two mixed van der Waerden numbers: proofs of Conjectures 4.1 and 4.2 of Maran, Reddy, Sharma and Tripathi*. Version 1.0.1. [Versioned research release](https://github.com/hrishikeshio/mixed-van-der-waerden-proofs/releases/tag/v1.0.1).

The proofs first appeared on 29 November 2026 (Bangkok) under the author's GitHub handle, **@hrishikeshio**. Version 1.0.1 supplies the author's full name for citation. [First release, v1.0.0](https://github.com/hrishikeshio/mixed-van-der-waerden-proofs/releases/tag/v1.0.0)

For a specific result, add “Conjecture 4.1” or “Conjecture 4.2” to the citation. The release includes [machine-readable citation metadata](CITATION.cff) and [BibTeX](CITATION.bib). The [credits](CREDITS.md) identify the separate contributions behind the two results.
