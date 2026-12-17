# Verification record

[Theorem 1 and the results of §6](../Solution.lean) are
`BoltzmannChallenge.finite_time_focusing`. The proof uses the
[definitions](../Boltzmann/ChallengeStatement/Statement.lean) of the
[standalone statement](../Challenge.lean). The
[correspondence tables](../CORRESPONDENCE.md) and
[proof choices](../DEVIATIONS.md) describe how these statements relate to
the manuscript.

## Build and audit

The [guarantees](../README.md#guarantees) list what the audit and the
comparison establish. The [build instructions](../README.md#building)
give the commands that reproduce them. The
[release gate](../.github/workflows/audit.yml) runs the same commands.

## Proof replay

For a second check on Linux, run [`scripts/replay-declarations.sh`](../scripts/replay-declarations.sh)
in a trusted checkout after the audit. It exports all names from
[the audit list](../scripts/audited-declarations.txt) with their full
dependencies and passes the export to `lake check --paranoid`. The
checkers are Lean's default and paranoid kernels, Lean4Lean, NanoDa,
con-leche and con-ron. The export is built locally and the kernels run
in bubblewrap.

Starting with the named declarations matters. A blanket export of
every compiled constant also includes unused compiler implementations
for recursion (`_unsafe_rec`). Several checkers reject these runtime
functions. The dependency check above confirms that the mathematical
results do not depend on them. The [standalone comparison](../scripts/verify-comparator.sh)
separately checks the main theorem against the independent statement.

## Scope of review

The checkers verify the Lean propositions. Lukas Niebel reviewed the Lean
statements and compared them with their
[TeX source](../manuscript/Boltzmann-singularity-focusing-noncutoff.tex).
Independent Codex and Claude agents also reviewed them. The supplemental
[full sphere proofs](../Boltzmann/Spherical/) were added after this review.
