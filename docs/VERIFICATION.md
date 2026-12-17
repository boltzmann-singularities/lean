# Verifying the Landau formalisation

The proof under review is [`LandauChallenge.manuscript`](../Solution.lean#L22). It has no arguments. The three propositions in its conclusion are defined in [Challenge.lean](../Challenge.lean), which imports only Mathlib and leaves this theorem as its single open exercise. The proof uses the [library copy](../Landau/ChallengeStatement/Statement.lean) of those definitions.

| Check | Result for the Lean sources of this branch |
| --- | --- |
| Lean and Mathlib | Lean 4.36.0, Mathlib [`fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) |
| Library | 45,032 lines in 363 modules under `Landau/` |
| Build and Batteries linter | Passed on Landau, Challenge and Solution with 7,299 build jobs including the audit executable. The challenge builds with its one deliberate warning. |
| Named checks | 200 matching type and axiom queries |
| Full dependency audit | 5,391 project constants and 64,346 additional dependencies, including private declarations |
| Kernel replay | 5,389 mathematical declarations accepted, including 4,338 kernel theorems |
| Project admissions and new axioms | None |
| Axioms encountered | `propext`, `Classical.choice`, `Quot.sound` |
| Independent statement comparison | 56,303 constants matched, including definition bodies. All five proof signatures and axiom closures checked. |
| Official Lake comparator | Accepted the combined theorem with Lean’s kernel, NanoDa and con-ron |
| Full proof export | All six checkers in `lake check --paranoid` accepted the 70,598-declaration export |
| Statement tests | 13 examples passed with warnings treated as errors |

The [checker transcript](checkers.txt) records the export digest, statement comparison, individual checker results, axiom report and verdict from the official comparator. The guide, test files and verification tooling have their own checks below.

## Reproduce the checks

Run these commands from the project root with Python 3.10 or later, Git and the [pinned Lean toolchain](../lean-toolchain). Allow space for the Mathlib cache and compiled libraries. The audit uses two Lean threads by default. On memory-constrained machines set `LEAN_NUM_THREADS=1`.

```sh
scripts/lake exe cache get
scripts/audit.sh
```

With a fresh Linux x86-64 installation, [scripts/bootstrap-lean.sh](../scripts/bootstrap-lean.sh) can install Lean and fetch the cache. The complete [audit script](../scripts/audit.sh) works in an extracted archive as well as in a Git checkout. Its query logs and replay roots go to `.lake/audit/`. The audit needs no typesetting tools.

For a first reading, load [Check.lean](../Check.lean) and [AxiomAudit.lean](../AxiomAudit.lean), or try this in a scratch buffer.

```lean
import Solution

#check LandauChallenge.manuscript
#print axioms LandauChallenge.manuscript
#print LandauChallenge.KineticFocusing
#print LandauChallenge.Solution
```

## What the audit measures

1. [Source checks](../scripts/check_sources.py) verify the pins, import boundaries, reachable modules, proof hygiene and agreement of the query lists. [Statement tests](../scripts/StatementTests.lean) import the problem alone. Their 13 examples include [uniqueness of the Sobolev representative](../scripts/StatementTests.lean#L24), integrability of [Schwartz pairings](../scripts/StatementTests.lean#L31) and [the weighted trace difference](../scripts/StatementTests.lean#L39), and [membership in the uniqueness class](../scripts/StatementTests.lean#L70). They also verify [rapid velocity decay](../scripts/StatementTests.lean#L95) and recover the full [matrix](../scripts/StatementTests.lean#L146) and [operator norm](../scripts/StatementTests.lean#L163) versions of (1.5).
2. [CheckDecls.lean](../CheckDecls.lean) reads all 365 project modules, counting the umbrella module and the solution. It verifies the theorem types and checks that the focusing proofs use the Fourier–Galerkin convergence and energy results independently of the alternate Euler construction. It checks the 200 [selected names](../scripts/audited-declarations.txt) and the 1,465 [guide citations](../blueprint/lean_decls) against the loaded environment.
3. The audit follows constants in both types and values, including proof terms. It traverses all project constants and rejects any axiom outside the three listed above. It replays the mathematical declarations on a fresh base containing only external imports.
4. Lean generates two implementation helpers, `Landau.Conservation.Invariant.ctorIdx._impl` and `Landau.Linear.euler._unsafe_rec`. The dependency audit includes both. They are excluded from mathematical replay, and the focusing proof does not use them. The checker rejects further such helpers. The independent export includes the logical declarations of the corresponding inductive type and total function.

## Independent checkers

Each of the first two commands includes the ordinary audit. The first runs Lean4Lean and NanoDa concurrently. The second runs the complete suite bundled with Lean 4.36 via `lake check --paranoid --from-export`. The third is the official Lake comparator for the combined theorem.

```sh
scripts/audit.sh --independent
scripts/audit.sh --paranoid
scripts/verify-comparator.sh
```

To retain an export after the ordinary audit, choose a fresh filename and run

```sh
scripts/lake env python3 -I scripts/replay.py .lake/audit/roots.txt --keep .lake/audit/project.ndjson
```

The [replay script](../scripts/replay.py) exports all mathematical roots with their dependencies. It verifies root coverage and the axiom set. The exporter includes additional declarations needed to reproduce inductive groups, so counts from different traversals need not agree. The recorded full export was 568,523,189 bytes with SHA-256 `82c774fd5a532b7e50f016a2b16162409f3713239c20d2589081b101e39fd0c9`. Two separate exports of the same build were byte-for-byte identical. The digest identifies the checked data, and each new run checks its own export.

[Compare.lean](../scripts/Compare.lean) uses `Lake.Check.compareAt` with no holes to compare the complete standalone export with the proof export. It checks the precise types of the focusing theorem, both proofs of Remark 2, sharpness and their combined theorem. As negative controls, we recompiled two separate modified copies of the problem and kept the original proof export fixed. Replacing $8\pi$ by $9\pi$ in the reaction term was rejected at `LandauChallenge.Equation`. Changing the mixed regularity threshold from 2 to 3 was rejected at `LandauChallenge.Sharpness`. Reproduce these controls by adding `--negative-controls` to the replay command above.

[The comparator script](../scripts/verify-comparator.sh) runs `lake comparator` on [Challenge.lean](../Challenge.lean) and [Solution.lean](../Solution.lean) with Lean’s kernel, NanoDa and con-ron. The only `sorry` in the repository is the deliberate proof hole at the end of the challenge. A [text check](../scripts/check-challenge-text.py) confirms that the library copy repeats the definitions character for character and that the solution states the theorem in the same words. [comparator.json](../comparator.json) permits only the three standard axioms and no definition holes.

Lake's comparator and paranoid mode require Bubblewrap and support for user namespaces. The checkers operate on local exports. The build, source checks and root coverage establish the link to the source tree. The machine used for this run had no `/run/user` mount point, so the Bubblewrap wrapper added an empty temporary `/run` before Lake's mount instructions. The checkers ran with Lake's network isolation enabled. On a host with the same mount issue, use the [tested wrapper](../scripts/bwrap-empty-run) for the Lake commands.

```sh
export COMPARATOR_BWRAP="$PWD/scripts/bwrap-empty-run"
```

## Mathematical review

Independent agent passes compared the physics, quantifiers, integrability conditions, constants and limiting conventions with the manuscript. The [correspondence table](../CORRESPONDENCE.md) and [register of differences](../DEVIATIONS.md) give the details. Kernel acceptance establishes the formal theorem. Lukas Niebel reviewed the Lean statements and compared them with their TeX source. Independent Codex and Claude agents also reviewed them.
