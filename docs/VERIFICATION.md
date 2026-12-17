# Verification record

[Theorem 1](../Solution.lean) is `BoltzmannSoftChallenge.finite_time_focusing`. The [definitions](../BoltzmannSoft/ChallengeStatement/Statement.lean) and [proof](../BoltzmannSoft/MainTheorem.lean) make the time interval, comparison class and singularity conclusions explicit. The [correspondence tables](../CORRESPONDENCE.md) and [proof choices](../DEVIATIONS.md) describe how these statements relate to the manuscript.

## Inputs

The proof sources use [Lean 4.36.0](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The [manifest](../lake-manifest.json) pins all nine packages.

To identify the same proof inputs independently of the Git history, run the following command in the repository root with GNU coreutils. It hashes the 374 tracked Lean files, the toolchain pin, the Lake configuration and manifest, and the Comparator configuration.

```sh
git ls-files -z -- '*.lean' lean-toolchain lakefile.toml lake-manifest.json comparator.json |
  LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The expected SHA-256 is `dec21d0b4531a310203ae73b46806fd6891fd4029f6effb65c12b7a1df8a8f00`. The SHA-256 of [the list of exported names](../scripts/audited-declarations.txt) is `79fa03081e1c35cd77180665d9f787e865ad79a80af0edeabb220652651cc9e0`.

## Reproduction

In a fresh clone with the pinned toolchain, run

```sh
lake exe cache get
bash scripts/audit.sh
bash scripts/verify-comparator.sh --paranoid
bash scripts/verify-library.sh --paranoid
```

The two replay commands use Linux and Bubblewrap with user namespaces enabled. The [build instructions](../README.md) cover toolchain installation and the shorter checks.

## Build and audit

The audit passed in the development checkout and in a separate GitHub clone. The clone started with no project build products. It reused cached third-party packages at the revisions in the manifest. It compiled all 368 library modules from source, including the two added at the proof revision above. The two final axiom reports were identical. Both Lean examples in the [README](../README.md) compiled in that clone.

| Check | Result |
|---|---|
| Library and `Solution` | Both built with warnings treated as errors. The Batteries linter passed for `BoltzmannSoft`. |
| Statement | All 32 definition blocks match the exercise. The theorem in `Solution.lean` has the same statement. |
| Declaration coverage | All 110 type checks passed. Lean resolved all 354 distinct declarations cited in the blueprint. |
| Axiom audit | Lean reported the dependencies of all 2,529 listed declarations. Every axiom belonged to the set `propext`, `Classical.choice`, `Quot.sound`. |

The declaration count covers 1,959 theorem headers, 474 definitions, 43 structures, 37 abbreviations, 13 instances and 3 inductive types. The replay includes their transitive dependencies, including generated declarations and private lemmas. Counts printed by individual checkers depend on how they count inductives, constructors and primitive constants.

## Proof replay

[Comparator](../scripts/verify-comparator.sh) built and exported the exercise and solution in a sandbox. It compared the elaborated theorem and the definitions reachable through its type, and checked the proof's axiom dependencies. The one `sorry` in [Challenge.lean](../Challenge.lean) marks the exercise. The solution and its imports span 191 project files. None imports `Challenge.lean`. The exercise and all 191 files matched the proof inputs above byte for byte.

[The library check](../scripts/verify-library.sh) exported all 2,529 listed names from a local build and ran the sandboxed checkers on that export. This includes proofs beyond Theorem 1, such as the planar result, the obstruction at large times and the alternative proofs of the critical Sobolev estimate and (2.10).

Both runs selected Lake's six checkers with `--paranoid`. Comparator completed in one run. During the library replay, a workspace interruption stopped the default kernel after the other five checkers had accepted the export. Running `lake check --from-export` on the same file completed the default kernel replay and Lake's axiom check. The 521,314,418-byte library export had SHA-256 `975b6f62b7dd8bcede0e6a99c4cdad75c95f03d6e5b36684de15acfd2361d6c6` before and after the resumed check.

| Checker | Theorem 1 via Comparator | Library export |
|---|---|---|
| Lean paranoid | Accepted | Accepted |
| lean4lean | Accepted | Accepted |
| NanoDa | Accepted | Accepted |
| con-leche | Accepted | Accepted |
| con-ron | Accepted | Accepted |
| Lean default | Accepted | Accepted |

For the export of Theorem 1, con-leche and con-ron each reported 60,993 accepted declarations. For the full library they each reported 63,636. These totals include Lean and Mathlib dependencies. Each checker also modelled the `Lean.Syntax` inductive block internally and checked its 30 generated records as declarations.

## Dependency checks

A separate traversal of the exported terms found all 32 exercise definitions in the dependencies of the theorem's type. The proof reaches 1,133 audited names, counting the theorem itself. The library replay also checks the other 1,396 audited names.

The two proofs of [critical Sobolev continuity](../BoltzmannSoft/Phase/Before.lean) and the two proofs of [the frequency profile](../BoltzmannSoft/Profile/Solution.lean) share supporting lemmas. The traversal confirmed that neither proof in either pair calls its counterpart, even indirectly. See the [velocity partition proof](../BoltzmannSoft/Phase/VelocityConvergence.lean) and the [annulus proof](../BoltzmannSoft/Profile/AnnularPolar.lean) for the alternative arguments.

## Scope of review

The checkers verify the Lean propositions. Lukas Niebel reviewed the Lean statements and compared them with their TeX source. Independent Codex and Claude agents also reviewed them. For a mathematical review, read [the quantified conclusion](../Solution.lean) together with [the mild equation and comparison class](../BoltzmannSoft/ChallengeStatement/Statement.lean#L152), [the limits](../BoltzmannSoft/ChallengeStatement/Statement.lean#L185) and [the clauses that use one solution](../BoltzmannSoft/ChallengeStatement/Statement.lean#L200).
