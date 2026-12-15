# From the manuscript to Lean

*Finite-time singularities for the Boltzmann equation in the periodic box: a kinetic focusing mechanism*

Manuscript SHA-256 `af699056705f8068a5e413969c618ca3e7fdd5c37d68b38788c5f67f11ffa076`.

## Conventions

Numbers and labels refer to this revision. The introduction is §1, the
construction through the focusing time (`sec:core`) §2, the regularity
before focusing (`sec:reg`) §3, the spatial regularity at the focusing
time (`sec:trace`) §4 and the global continuation (`sec:global`) §5. All
short declaration names belong to `BoltzmannBlowup`. The periodic
development carries the prefix `Torus.`, and names without it come from
the whole-space library on which it builds. The standalone theorem in
[Solution.lean](Solution.lean) is printed with its full name. Each row
links the files containing the named declarations. The
[module map](docs/MODULE_MAP.md) gives the dependencies by topic, and the
[blueprint](blueprint/src/content.tex) explains the estimates.

The status `definition` specifies notation or a predicate. A result marked
`proved` has the stated mathematical content using the conventions in
[Part A](DEVIATIONS.md#standing-conventions) of the deviation log.
`proved*` links to a difference of form, argument or strength.
`not formalised` marks context outside the proof. An intermediate estimate
can use hypotheses that later lemmas establish. Theorem 1 and the
compared theorem are closed.

## Main result and the standalone statement

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Theorem 1 (`theo:main`) | `Torus.TorusTheorem`, `Torus.torusTheorem` | [Torus/Statement](BoltzmannBlowup/Torus/Statement.lean), [Torus/Main](BoltzmannBlowup/Torus/Main.lean) | `proved*` | [B1](DEVIATIONS.md#b1). One threshold ε₀, one constant C and one function T ↦ C_T serve every amplitude 0 < ε ≤ ε₀. The amplitude ε is `d`. |
| One threshold for all clauses | `Torus.ε₁`, `Torus.ε₂`, `Torus.ε₂_le`, `Torus.slabFacts_of_fourier`, `Torus.global_continuation`, `Torus.slab_fourier_endpoints` | [Torus/Construction/Slab](BoltzmannBlowup/Torus/Construction/Slab.lean), [Torus/Construction/Facts](BoltzmannBlowup/Torus/Construction/Facts.lean), [Torus/Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean), [Torus/Fourier/Endpoints](BoltzmannBlowup/Torus/Fourier/Endpoints.lean) | `proved*` | [B1](DEVIATIONS.md#b1). The threshold of Theorem 1 is the minimum of ε₂ and of the thresholds of §3, §4 and §5. The constants C and C_T are chosen before the amplitude. |
| The datum (1.2) is positive, analytic, of finite energy and in H^{15/4} | `Torus.DatumProperties`, `Torus.datum_properties`, `Torus.datum_pos`, `Torus.datum_periodic`, `Torus.datum_analyticOnNhd`, `Torus.datum_energy_phase`, `Torus.datum_phaseSobolev` | [Torus/Statement](BoltzmannBlowup/Torus/Statement.lean), [Torus/Datum/Properties](BoltzmannBlowup/Torus/Datum/Properties.lean), [Torus/Construction/Lattice](BoltzmannBlowup/Torus/Construction/Lattice.lean), [Torus/Datum/Analytic](BoltzmannBlowup/Torus/Datum/Analytic.lean) | `proved*` | [B-Datum](DEVIATIONS.md#b-datum), [C2.1a](DEVIATIONS.md#c2-1a), [C2.1b](DEVIATIONS.md#c2-1b). Every positive amplitude is allowed. |
| Global strictly positive conservative mild solution | `Torus.Solution`, `Torus.focusing_through_one`, `Torus.global_continuation` | [Torus/Statement](BoltzmannBlowup/Torus/Statement.lean), [Torus/Construction/Core](BoltzmannBlowup/Torus/Construction/Core.lean), [Torus/Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean) | `proved*` | [B-Solution](DEVIATIONS.md#b-solution), [E-Lines](DEVIATIONS.md#e-lines). The solution of §2 on [0,2] is continued by §5 as the same function. |
| The integrated equation on every characteristic | `Torus.Solution`, `Torus.MildLine`, `Torus.global_continuation` | [Torus/Statement](BoltzmannBlowup/Torus/Statement.lean), [Torus/Defs](BoltzmannBlowup/Torus/Defs.lean), [Torus/Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean) | `proved*` | [E-Lines](DEVIATIONS.md#e-lines), [B-Solution](DEVIATIONS.md#b-solution). The mild equation holds on every free line, not only almost every one, for all times T ≥ 0. |
| Uniqueness up to equality almost everywhere | `Torus.Solution`, `Torus.unique_of_density` | [Torus/Statement](BoltzmannBlowup/Torus/Statement.lean), [Torus/Conservation/Uniqueness](BoltzmannBlowup/Torus/Conservation/Uniqueness.lean) | `proved*` | [B-Unique](DEVIATIONS.md#b-unique). Uniqueness holds on every [0,T], also through the focus. |
| Continuity, finite absolute entropy and C([0,∞), L¹(V² dx dv)) | `Torus.slab_continuity`, `Torus.slab_entropy`, `Torus.slab_conservation`, `Torus.global_continuation` | [Torus/Conservation/Continuity](BoltzmannBlowup/Torus/Conservation/Continuity.lean), [Torus/Conservation/Entropy](BoltzmannBlowup/Torus/Conservation/Entropy.lean), [Torus/Conservation/Laws](BoltzmannBlowup/Torus/Conservation/Laws.lean), [Torus/Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean) | `proved*` | [B-Solution](DEVIATIONS.md#b-solution). Continuity is joint on [0,∞) × 𝕋³ × ℝ³. |
| f ≤ C_T ε B(V) and ∫₀ᵀ ‖ρ_f(t)‖_∞ dt < ∞ | `Torus.slab_profile`, `Torus.slab_density`, `Torus.P_le_B`, `Torus.W_le_B`, `Torus.apriori_weighted` | [Torus/Construction/SlabFacts](BoltzmannBlowup/Torus/Construction/SlabFacts.lean), [Torus/Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean), [Torus/Global/Weighted](BoltzmannBlowup/Torus/Global/Weighted.lean) | `proved*` | [B-Solution](DEVIATIONS.md#b-solution), [C5c](DEVIATIONS.md#c5c). C_T depends only on T, not on the amplitude. The density bound is imposed off the null set of times {1}. |
| sup f ≤ Cε | `Torus.slab_le_const`, `Torus.apriori_sup` | [Torus/Construction/SlabFacts](BoltzmannBlowup/Torus/Construction/SlabFacts.lean), [Torus/Global/Sup](BoltzmannBlowup/Torus/Global/Sup.lean) | `proved*` | [B1](DEVIATIONS.md#b1), [C5e](DEVIATIONS.md#c5e). The constant does not depend on the amplitude or the time. |
| f ∈ C¹([0,1) × 𝕋³ × ℝ³), derivatives through order eight and the equation before time one | `Torus.slab_phase_smooth`, `Torus.slabSol_hasDerivWithinAt`, `Torus.contDiffOn_one_of_characteristic` | [Torus/Regularity/BeforeFocus](BoltzmannBlowup/Torus/Regularity/BeforeFocus.lean), [Torus/Conservation/Continuity](BoltzmannBlowup/Torus/Conservation/Continuity.lean) | `proved*` | [B-Regular](DEVIATIONS.md#b-regular), [C3c](DEVIATIONS.md#c3c). The derivatives at t = 0 are one-sided. |
| The collision integrals before time one | `Torus.Solution`, `Torus.conservation_slice_integrable` | [Torus/Statement](BoltzmannBlowup/Torus/Statement.lean), [Torus/Conservation/Energy](BoltzmannBlowup/Torus/Conservation/Energy.lean) | `proved*` | [B-Regular](DEVIATIONS.md#b-regular). The gain and loss integrals converge absolutely at every point for 0 ≤ t < 1, so the pointwise equation has finite right-hand side. |
| f ∈ C([0,2], H^{15/4}) | `Torus.sobolev_lt_top_of_fourierBounds`, `Torus.endpoint_slab_sobolev_continuous`, `Torus.slab_fourier_endpoints` | [Torus/Fourier/Sobolev](BoltzmannBlowup/Torus/Fourier/Sobolev.lean), [Torus/Fourier/SobolevContinuity](BoltzmannBlowup/Torus/Fourier/SobolevContinuity.lean), [Torus/Fourier/Endpoints](BoltzmannBlowup/Torus/Fourier/Endpoints.lean) | `proved*` | [B-Hs](DEVIATIONS.md#b-sobolev-continuity), [C4e](DEVIATIONS.md#c4e). Continuity is stated for the squared norm of the difference. |
| The limits (1.3), `eq:sing` | `Torus.slab_density_atTop`, `Torus.collisionRhs_origin_atBot`, `Torus.slab_continuity` | [Torus/Construction/SlabFacts](BoltzmannBlowup/Torus/Construction/SlabFacts.lean), [Torus/Construction/Breakdown](BoltzmannBlowup/Torus/Construction/Breakdown.lean), [Torus/Conservation/Continuity](BoltzmannBlowup/Torus/Conservation/Continuity.lean) | `proved*` | [B-Sing](DEVIATIONS.md#b-sing), [C3d](DEVIATIONS.md#c3d). The time derivative is the two-sided derivative at x = v = 0. |
| Loss of C^{2,α} regularity (1.4), `eq:holder` | `Torus.holderNorm`, `Torus.slab_losses_of`, `Torus.slab_losses` | [Torus/Statement](BoltzmannBlowup/Torus/Statement.lean), [Torus/Losses/Leading](BoltzmannBlowup/Torus/Losses/Leading.lean), [Torus/Losses/Assembly](BoltzmannBlowup/Torus/Losses/Assembly.lean) | `proved*` | [B-Holder](DEVIATIONS.md#b-holder), [C4i](DEVIATIONS.md#c4i). Every open U ∋ 0 and 1/2 < α < 1. The norm is finite on [0,1) and infinite at t = 1. |
| Loss of mixed Sobolev regularity (1.5), `eq:sob` | `Torus.Cutoff`, `Torus.mixedSobolevSq`, `Torus.slab_losses_of`, `Torus.slab_losses` | [Torus/Statement](BoltzmannBlowup/Torus/Statement.lean), [Torus/Losses/Leading](BoltzmannBlowup/Torus/Losses/Leading.lean), [Torus/Losses/Assembly](BoltzmannBlowup/Torus/Losses/Assembly.lean) | `proved*` | [B-Sobolev](DEVIATIONS.md#b-sobolev), [C4i](DEVIATIONS.md#c4i). Every cutoff and 4 < s ≤ 8, with the value ⊤ at t = 1 for every s > 4. |
| The endpoint bounds | `Torus.endpoint_holder_of_coeff`, `Torus.endpoint_slab_cutoff_sobolev`, `Torus.slab_fourier_endpoints` | [Torus/Fourier/HolderEndpoint](BoltzmannBlowup/Torus/Fourier/HolderEndpoint.lean), [Torus/Fourier/LocalEndpoint](BoltzmannBlowup/Torus/Fourier/LocalEndpoint.lean), [Torus/Fourier/Endpoints](BoltzmannBlowup/Torus/Fourier/Endpoints.lean) | `proved*` | [B-Endpoint](DEVIATIONS.md#b-endpoint), [C4f](DEVIATIONS.md#c4f). Each slice f(t,·,v) is C² and its C^{2,1/2} norm is at most Cε, with C independent of t ∈ [0,2], v and ε. |
| Standalone formulation of Theorem 1 | `torus_challenge_statement`, `BoltzmannBlowupTorusChallenge.periodic_focusing` | [TorusChallenge/Main](BoltzmannBlowup/TorusChallenge/Main.lean), [Solution](Solution.lean) | `proved*` | [B-Challenge](DEVIATIONS.md#b-challenge). All clauses in one conjunction, with definitions that import only Mathlib. |

## §1.1 · The problem at hand

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Phase space 𝕋³ × ℝ³ | `Torus.Lattice`, `Torus.lat`, `Torus.Periodic`, `Torus.cell`, `Torus.phase`, `Torus.ρ` | [Torus/Defs](BoltzmannBlowup/Torus/Defs.lean) | `definition` | [A-Torus](DEVIATIONS.md#a-torus). Periodic functions on ℝ³ × ℝ³, integrated over the unit cell. |
| Equation (1.1), `eq:boltz` | `Torus.κ`, `Kernel.constant`, `postV`, `postW`, `gainTerm`, `gain`, `loss`, `collisionRhs` | [Torus/Defs](BoltzmannBlowup/Torus/Defs.lean), [Conventions](BoltzmannBlowup/Conventions.lean), [Collision/Geometry](BoltzmannBlowup/Collision/Geometry.lean), [Collision/Operator](BoltzmannBlowup/Collision/Operator.lean), [Characteristics/LossLine](BoltzmannBlowup/Characteristics/LossLine.lean), [Comparison/Data](BoltzmannBlowup/Comparison/Data.lean) | `definition` | [A-Kernel](DEVIATIONS.md#a-kernel). The operator of the whole-space library with the constant kernel. |
| The constant kernel | `Torus.kappa_rpow`, `Torus.loss_kappa`, `Torus.gainTerm_kappa` | [Torus/Construction/Iteration](BoltzmannBlowup/Torus/Construction/Iteration.lean) | `proved` | The kernel carries no speed factor and the loss frequency is the density ρ_h. |
| Angular measure and collision invariants | `scattering`, `collisionMeasure`, `collision_momentum`, `collision_energy` | [Collision/OriginBound](BoltzmannBlowup/Collision/OriginBound.lean), [Collision/Origin](BoltzmannBlowup/Collision/Origin.lean), [Collision/Geometry](BoltzmannBlowup/Collision/Geometry.lean) | `proved` | Surface measure divided by 4π. Collisions preserve momentum and energy. |
| Free transport focuses the packets at the origin | `Torus.free`, `Torus.free_le_H`, `Torus.H_transported`, `Torus.W_transported` | [Torus/Defs](BoltzmannBlowup/Torus/Defs.lean), [Torus/Construction/Lattice](BoltzmannBlowup/Torus/Construction/Lattice.lean) | `proved` | The packets centred at −v modulo ℤ³ meet at x = 0 at time one. |
| ∫ f_in(−v,v) dv = ∞ | `Torus.wholeSpace_le_datum`, `free_nonintegrable_at_focus` | [Torus/Construction/Origin](BoltzmannBlowup/Torus/Construction/Origin.lean), [Singularity/Mechanism](BoltzmannBlowup/Singularity/Mechanism.lean) | `proved*` | [C3d](DEVIATIONS.md#c3d). The term k = 0 of (1.2) is the whole-space datum at γ = 0, whose integral on the focusing slice diverges. |
| Weights L, B, D, A and the exponents q, β | `Torus.B`, `Torus.D`, `Torus.A`, `Torus.energy_exponent` | [Torus/Defs](BoltzmannBlowup/Torus/Defs.lean), [Torus/Construction/Scalar](BoltzmannBlowup/Torus/Construction/Scalar.lean) | `definition` | [A-Kernel](DEVIATIONS.md#a-kernel). B and D are the whole-space profile and width at γ = 0. q + 3β = 41/40. |
| Datum (1.2), `eq:data` | `Torus.datum`, `Torus.datum_eq_theta`, `Torus.theta` | [Torus/Defs](BoltzmannBlowup/Torus/Defs.lean), [Torus/Construction/Lattice](BoltzmannBlowup/Torus/Construction/Lattice.lean) | `definition` | [A-Kernel](DEVIATIONS.md#a-kernel). The lattice periodisation of the whole-space datum, a scaled lattice Gaussian sum. |
| Mild and conservative mild solutions | `Torus.MildLine`, `Torus.ConservesMoment`, `Torus.Conserved`, `Torus.ConservativeMildOn` | [Torus/Defs](BoltzmannBlowup/Torus/Defs.lean) | `definition` | [A-Mild](DEVIATIONS.md#a-mild). The equation holds for every endpoint on almost every free line. |

## §1.2 · Main result and remarks

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| H^s on 𝕋³ × ℝ³ and s* = 15/4 | `Torus.phaseCoeff`, `Torus.phaseSobolevSq`, `Torus.sStar`, `Torus.sobolev_exponents` | [Torus/Statement](BoltzmannBlowup/Torus/Statement.lean), [Torus/Construction/Scalar](BoltzmannBlowup/Torus/Construction/Scalar.lean) | `definition` | [A-Fourier](DEVIATIONS.md#a-fourier). Squared norm with values in [0,∞]. |
| Norms in (1.4)–(1.5) | `Torus.xCoeff`, `Torus.mixedSobolevSq`, `Torus.holderNorm`, `Torus.Cutoff` | [Torus/Statement](BoltzmannBlowup/Torus/Statement.lean) | `definition` | [A-Fourier](DEVIATIONS.md#a-fourier), [B-Sobolev](DEVIATIONS.md#b-sobolev). Cutoffs are periodic in x and compactly supported in v. |
| Statement of Theorem 1 | `Torus.DatumProperties`, `Torus.Solution`, `Torus.TorusTheorem` | [Torus/Statement](BoltzmannBlowup/Torus/Statement.lean) | `definition` | [B-Solution](DEVIATIONS.md#b-solution). One field of `Solution` for each clause. The constants C and C_T are parameters of `Solution`, so they are chosen before the amplitude. |
| Remark 2, construction through time one from §§2–3 | `Torus.focusing_construction`, `Torus.focusing_through_one` | [Torus/Construction/DensitySingularity](BoltzmannBlowup/Torus/Construction/DensitySingularity.lean), [Torus/Construction/Core](BoltzmannBlowup/Torus/Construction/Core.lean) | `proved*` | [E-Sandwich](DEVIATIONS.md#e-sandwich). The solution on [0,2] and (1.3) use only §2 and §3.4. |
| ε₀ computable from the proof | | | `not formalised` | [D-Threshold](DEVIATIONS.md#d-threshold). The statement asserts that some ε₀ > 0 exists; no explicit value is given. |
| Remark 2, sup_x f_in, s > 15/4, velocity weights, hard potentials | | | `not formalised` | [D-Remarks](DEVIATIONS.md#d-remarks). |
| Remark 3, regularity before focusing | | | `not formalised` | [D-Remarks](DEVIATIONS.md#d-remarks). The companion note is outside this formalisation. |

## §1.3 · Previous results

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| The compression of Nikol'skii on ℝ³ | `compression`, `compression_local_maxwellian`, `compression_infinite_mass`, `compression_density_atTop`, `compression_gain_eq_loss` | [Compression/Maxwellian](BoltzmannBlowup/Compression/Maxwellian.lean), [Compression/Density](BoltzmannBlowup/Compression/Density.lean), [Compression/Equation](BoltzmannBlowup/Compression/Equation.lean) | `proved` | [D-Literature](DEVIATIONS.md#d-literature). Whole-space library. Infinite mass, Q = 0 and density blow-up everywhere. |
| V^r f ∈ C([0,2], L²_v H^s_x) for s + 3r/2 ≤ 15/4 | | | `not formalised` | [D-Literature](DEVIATIONS.md#d-literature). |
| Comparison with earlier work | | | `not formalised` | [D-Literature](DEVIATIONS.md#d-literature). |

## §2.1 · The initial datum (`sec:core`)

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Normal convergence and real analyticity | `Torus.datum_analyticOnNhd` | [Torus/Datum/Analytic](BoltzmannBlowup/Torus/Datum/Analytic.lean) | `proved*` | [C2.1a](DEVIATIONS.md#c2-1a). Summable power series on ℝ³ × ℝ³, without a complex extension. |
| Unfolding in x and finite energy | `Torus.lintegral_cell_unfold`, `Torus.datum_cell_lintegral`, `Torus.datum_integrable`, `Torus.datum_energy_phase` | [Torus/Datum/Properties](BoltzmannBlowup/Torus/Datum/Properties.lean) | `proved` | The cell integral is επ^{3/2} B(V) A(V)^{−3/2}. |
| Fourier coefficients (2.1), `eq:gauss` | `Torus.xCoeff_datum`, `Torus.phaseCoeff_datum`, `Torus.amp` | [Torus/Datum/Properties](BoltzmannBlowup/Torus/Datum/Properties.lean), [Torus/Datum/Symbol](BoltzmannBlowup/Torus/Datum/Symbol.lean) | `proved` | Closed form ε B(V)(π/A(V))^{3/2} e^{−π²‖k‖²/A(V)} in the variable Y = x + v. |
| The datum belongs to H^{15/4} | `Torus.amp_deriv_le`, `Torus.datum_phaseSobolev` | [Torus/Datum/Symbol](BoltzmannBlowup/Torus/Datum/Symbol.lean), [Torus/Datum/Properties](BoltzmannBlowup/Torus/Datum/Properties.lean) | `proved*` | [C2.1b](DEVIATIONS.md#c2-1b). The radial integrand is V^{−3} L^{−129/80}. |
| Divergence of the norm of the datum for s > 15/4 | | | `not formalised` | [D-Remarks](DEVIATIONS.md#d-remarks). |

## §2.2 · Counting translates

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Weights (2.2), `eq:weights` | `Torus.τ`, `Torus.K`, `Torus.δ`, `Torus.H`, `Torus.P`, `Torus.W`, `Torus.K_one` | [Torus/Defs](BoltzmannBlowup/Torus/Defs.lean), [Torus/Construction/Scalar](BoltzmannBlowup/Torus/Construction/Scalar.lean) | `definition` | [A-Exceptional](DEVIATIONS.md#a-exceptional). Lean gives K(1) = 0. |
| H and W are transported and bounded | `Torus.H_transported`, `Torus.W_transported`, `Torus.H_le`, `Torus.datum_le_H` | [Torus/Construction/Lattice](BoltzmannBlowup/Torus/Construction/Lattice.lean) | `proved` | The datum is dominated by H at time zero. |
| Counting on affine planes (2.3), `eq:count` | `Torus.shell`, `Torus.gaussSum`, `Torus.gaussSum_le_small`, `Torus.counting_lintegral_ball_gaussSum` | [Torus/Construction/Counting](BoltzmannBlowup/Torus/Construction/Counting.lean) | `proved*` | [C2.2a](DEVIATIONS.md#c2-2a). Gaussian products on subspaces and tiling by unit cells. |
| Plane, density and potential estimates (2.4), `eq:plane` | `Torus.plane_estimate`, `Torus.density_estimate`, `Torus.potential_estimate` | [Torus/Construction/Counting](BoltzmannBlowup/Torus/Construction/Counting.lean) | `proved*` | [C2.2a](DEVIATIONS.md#c2-2a), [A-Exceptional](DEVIATIONS.md#a-exceptional). For t ∈ [0,2] with t ≠ 1. |

## §2.3 · The gain term

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Carleman's representation (2.5), `eq:carl` | `Torus.carleman`, `lintegral_postW_fixed` | [Torus/Construction/Carleman](BoltzmannBlowup/Torus/Construction/Carleman.lean), [Collision/RadialChange](BoltzmannBlowup/Collision/RadialChange.lean) | `proved*` | [C2.3a](DEVIATIONS.md#c2-3a). Nonnegative measurable integrands of the outgoing velocities. |
| Restriction to the faster partner | `Torus.bracket_carleman`, `Torus.bracket_fast`, `Torus.gain_le_two_fast`, `Torus.plane_fast` | [Torus/Construction/GainBound](BoltzmannBlowup/Torus/Construction/GainBound.lean) | `proved` | The faster outgoing velocity has bracket at least V/√2. |
| Gain of the weight (2.6), `eq:gain` | `Torus.gain_estimate`, `Torus.integral_K`, `Torus.integral_K_sq` | [Torus/Construction/GainBound](BoltzmannBlowup/Torus/Construction/GainBound.lean), [Torus/Construction/Scalar](BoltzmannBlowup/Torus/Construction/Scalar.lean) | `proved*` | [A-Exceptional](DEVIATIONS.md#a-exceptional). ∫₀² K = 3 and ∫₀² K² = 6. |
| Tails and continuity of the collision terms | `Torus.density_tail`, `Torus.gain_tail`, `Torus.slabMap_continuousOn`, `Torus.collisionRhs_continuousOn` | [Torus/Conservation/VelocityTail](BoltzmannBlowup/Torus/Conservation/VelocityTail.lean), [Torus/Conservation/SlabMapContinuity](BoltzmannBlowup/Torus/Conservation/SlabMapContinuity.lean) | `proved` | Truncation at fixed relative velocity, uniformly on compact time intervals. |

## §2.4 · Positive iteration

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| The map (2.7), `eq:map` | `Torus.positiveMap`, `Torus.LineWeight`, `Torus.WBall`, `Torus.slabMap`, `Torus.W_lineWeight` | [Torus/Defs](BoltzmannBlowup/Torus/Defs.lean), [Torus/Construction/Iteration](BoltzmannBlowup/Torus/Construction/Iteration.lean), [Torus/Construction/DensitySingularity](BoltzmannBlowup/Torus/Construction/DensitySingularity.lean) | `definition` | [C2.4a](DEVIATIONS.md#c2-4a). A general transported weight with two line estimates. The slab map vanishes off [0,2]. |
| Contraction, fixed point and the sandwich (2.8), `eq:sandwich` | `Torus.slabMap_ball`, `Torus.slabMap_contract`, `Torus.wball_iteration`, `Torus.exists_slab_solution`, `Torus.slabSol`, `Torus.slabSol_spec` | [Torus/Construction/Iteration](BoltzmannBlowup/Torus/Construction/Iteration.lean), [Torus/Construction/Slab](BoltzmannBlowup/Torus/Construction/Slab.lean) | `proved*` | [C2.4a](DEVIATIONS.md#c2-4a), [E-Sandwich](DEVIATIONS.md#e-sandwich). Both sides of (2.8) hold at every point, including t = 1. |
| Continuity and uniform convergence of the iterates | `Torus.slabIter_continuousOn`, `Torus.slabIter_tendstoUniformly`, `Torus.slabSol_continuousOn` | [Torus/Conservation/Continuity](BoltzmannBlowup/Torus/Conservation/Continuity.lean) | `proved` | Continuity on [0,2] × ℝ⁶, through the focus. |
| The integrated equation on every characteristic | `Torus.slab_mild_line`, `Torus.slabSol_mildLine` | [Torus/Construction/Equation](BoltzmannBlowup/Torus/Construction/Equation.lean), [Torus/Construction/Slab](BoltzmannBlowup/Torus/Construction/Slab.lean) | `proved*` | [E-Lines](DEVIATIONS.md#e-lines). Variation of constants on every line of [0,2]. |
| Signed iteration (2.9), `eq:signed` | `Torus.signedSlabMap`, `Torus.signedIter`, `Torus.signedIter_tendsto`, `Torus.signed_iteration` | [Torus/Regularity/Signed](BoltzmannBlowup/Torus/Regularity/Signed.lean), [Torus/Fourier/SignedInput](BoltzmannBlowup/Torus/Fourier/SignedInput.lean) | `proved` | The signed iterates converge to the same solution. |

## §2.5 · Conservation and uniqueness

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Energies of the positive iterates | `Torus.conservation_iter_step`, `Torus.conservation_iter_energy`, `Torus.conservation_sol_energy` | [Torus/Conservation/Energy](BoltzmannBlowup/Torus/Conservation/Energy.lean) | `proved*` | [C2.5a](DEVIATIONS.md#c2-5a). The energy of the solution is at most twice the initial energy by Fatou's lemma. |
| Conservation through the focus | `Torus.conservation_phase_balance`, `Torus.conservation_sol_conserved`, `Torus.slab_conservation` | [Torus/Conservation/Energy](BoltzmannBlowup/Torus/Conservation/Energy.lean), [Torus/Conservation/Laws](BoltzmannBlowup/Torus/Conservation/Laws.lean) | `proved*` | [C2.5a](DEVIATIONS.md#c2-5a). Momentum is recovered from nonnegative invariants. |
| Weighted L¹ continuity | `Torus.conservation_tendsto_shear_phase`, `Torus.conservation_sol_continuous` | [Torus/Conservation/ShearContinuity](BoltzmannBlowup/Torus/Conservation/ShearContinuity.lean), [Torus/Conservation/Laws](BoltzmannBlowup/Torus/Conservation/Laws.lean) | `proved` | Strong continuity of the free shear in L¹(𝕋³ × ℝ³). |
| Entropy and the H-theorem | `Torus.slab_log_bound`, `Torus.slab_entropy`, `Torus.entropy_H_theorem`, `Torus.entropy_chain` | [Torus/Conservation/Entropy](BoltzmannBlowup/Torus/Conservation/Entropy.lean), [Torus/Conservation/EntropyExchange](BoltzmannBlowup/Torus/Conservation/EntropyExchange.lean), [Torus/Conservation/EntropyChain](BoltzmannBlowup/Torus/Conservation/EntropyChain.lean) | `proved*` | [C2.5b](DEVIATIONS.md#c2-5b). abs(log f) ≤ C V² and ∬ f log f is at most its initial value. |
| Uniqueness after Lu | `Torus.unique_of_density`, `Torus.uniqueness_gain_lintegral`, `Torus.uniqueness_gronwall`, `Comparison.positive_rhs_le` | [Torus/Conservation/Uniqueness](BoltzmannBlowup/Torus/Conservation/Uniqueness.lean), [Torus/Conservation/UniquenessTools](BoltzmannBlowup/Torus/Conservation/UniquenessTools.lean), [Comparison/Pointwise](BoltzmannBlowup/Comparison/Pointwise.lean) | `proved*` | [C2.5c](DEVIATIONS.md#c2-5c), [B-Unique](DEVIATIONS.md#b-unique). Only a density majorant integrable in time is needed. |

## §3.1 · Derivatives in the moving frame (`sec:reg`)

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Z, P_* and W_* | `Torus.Pstar`, `Torus.Wstar`, `Torus.frameMap`, `Torus.movingFrame` | [Torus/Defs](BoltzmannBlowup/Torus/Defs.lean), [Torus/Regularity/Jet](BoltzmannBlowup/Torus/Regularity/Jet.lean) | `definition` | [C3a](DEVIATIONS.md#c3a). The moving frame y = x + τv turns Z into a velocity derivative. |
| Plane estimate for W_* before time S | `Torus.planeStar_plane`, `Torus.jetEst_plane_star`, `Torus.jetEst_mixed_gain` | [Torus/Regularity/PlaneStar](BoltzmannBlowup/Torus/Regularity/PlaneStar.lean), [Torus/Regularity/OrderZero](BoltzmannBlowup/Torus/Regularity/OrderZero.lean) | `proved*` | [C2.2b](DEVIATIONS.md#c2-2b). δ is replaced by 4/3 and K by a constant. |
| Order zero and the datum in the moving frame | `Torus.jetEst_collision_zero`, `Torus.jetEst_free_jet`, `Torus.volterra_collision_zero`, `Torus.volterra_free_jet` | [Torus/Regularity/OrderZero](BoltzmannBlowup/Torus/Regularity/OrderZero.lean), [Torus/Regularity/FreeDatum](BoltzmannBlowup/Torus/Regularity/FreeDatum.lean), [Torus/Regularity/VolterraInput](BoltzmannBlowup/Torus/Regularity/VolterraInput.lean) | `proved` | The free datum costs C ε H in every derivative through order eight. |
| Density identity (3.1), `eq:density` | `Torus.collReg_loss_regular`, `Torus.bilinEst_density_bound` | [Torus/Regularity/Density](BoltzmannBlowup/Torus/Regularity/Density.lean), [Torus/Regularity/BilinearLoss](BoltzmannBlowup/Torus/Regularity/BilinearLoss.lean) | `proved*` | [C3a](DEVIATIONS.md#c3a). Position derivatives of ρ are integrals of pure Z derivatives. |

## §3.2 · Differentiating the distant part of the gain

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| The norms N_k | `Torus.jetNorm`, `Torus.jet_domination`, `Torus.volterraNorm`, `Torus.volterra_norm_eight` | [Torus/Regularity/Jet](BoltzmannBlowup/Torus/Regularity/Jet.lean), [Torus/Regularity/JetNorm](BoltzmannBlowup/Torus/Regularity/JetNorm.lean) | `definition` | [C3a](DEVIATIONS.md#c3a). Orders through eight. |
| Derivative estimate (3.2), `eq:dergain` | `Torus.gainDeriv_trunc_bound`, `Torus.bilinEst_gain_bound`, `Torus.bilinEst_loss_bound`, `Torus.volterra_collision_bilinear` | [Torus/Regularity/GainDerivative](BoltzmannBlowup/Torus/Regularity/GainDerivative.lean), [Torus/Regularity/BilinearGain](BoltzmannBlowup/Torus/Regularity/BilinearGain.lean), [Torus/Regularity/BilinearLoss](BoltzmannBlowup/Torus/Regularity/BilinearLoss.lean), [Torus/Regularity/VolterraInput](BoltzmannBlowup/Torus/Regularity/VolterraInput.lean) | `proved*` | [C3b](DEVIATIONS.md#c3b). Uniform in the truncation. The bilinear form follows by polarisation. |
| Truncation and the near part abs(g) ≤ 16V | `Torus.gainRegCut`, `Torus.gainRegTrunc`, `Torus.gainDeriv_part_split`, `Torus.gainDeriv_near_bound` | [Torus/Regularity/DistantGain](BoltzmannBlowup/Torus/Regularity/DistantGain.lean), [Torus/Regularity/GainNear](BoltzmannBlowup/Torus/Regularity/GainNear.lean) | `proved*` | [C3b](DEVIATIONS.md#c3b). Split at abs(g)/V between 8 and 16. |
| Frames on (u − v)^⊥ for the distant part | `Torus.carlemanRot`, `Torus.carleman_lintegral_rep`, `Torus.carleman_geo_bound`, `Torus.distant_rep`, `Torus.distant_jet` | [Torus/Regularity/CarlemanFastRep](BoltzmannBlowup/Torus/Regularity/CarlemanFastRep.lean), [Torus/Regularity/CarlemanGeometry](BoltzmannBlowup/Torus/Regularity/CarlemanGeometry.lean), [Torus/Regularity/DistantRep](BoltzmannBlowup/Torus/Regularity/DistantRep.lean), [Torus/Regularity/DistantJet](BoltzmannBlowup/Torus/Regularity/DistantJet.lean) | `proved*` | [C3b](DEVIATIONS.md#c3b). Explicit rotations replace charts on the sphere. |
| Dyadic sums and the Cauchy property | `Torus.carleman_count_tail`, `Torus.distant_count`, `Torus.countTail_moment`, `Torus.gainDeriv_distant_bound`, `Torus.gainReg_core_cauchy` | [Torus/Regularity/CarlemanCount](BoltzmannBlowup/Torus/Regularity/CarlemanCount.lean), [Torus/Regularity/DistantCount](BoltzmannBlowup/Torus/Regularity/DistantCount.lean), [Torus/Regularity/TailCounting](BoltzmannBlowup/Torus/Regularity/TailCounting.lean), [Torus/Regularity/GainDerivative](BoltzmannBlowup/Torus/Regularity/GainDerivative.lean), [Torus/Regularity/DistantGain](BoltzmannBlowup/Torus/Regularity/DistantGain.lean) | `proved*` | [C3b](DEVIATIONS.md#c3b). The differentiated truncations are locally uniformly Cauchy. |

## §3.3 · Convergence

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| The two Volterra inequalities | `Torus.volterra_step`, `Torus.signedIter_jet_volterra`, `Torus.volterra_factorial` | [Torus/Regularity/VolterraStep](BoltzmannBlowup/Torus/Regularity/VolterraStep.lean), [Torus/Regularity/Volterra](BoltzmannBlowup/Torus/Regularity/Volterra.lean), [Torus/Regularity/Jet](BoltzmannBlowup/Torus/Regularity/Jet.lean) | `proved*` | [C3c](DEVIATIONS.md#c3c). Factorial summability of the differences. |
| Locally uniform convergence of the phase derivatives | `Torus.signedIter_factorial`, `Torus.slab_limit_regular`, `Torus.slab_phase_smooth` | [Torus/Regularity/BeforeFocus](BoltzmannBlowup/Torus/Regularity/BeforeFocus.lean), [Torus/Regularity/Limit](BoltzmannBlowup/Torus/Regularity/Limit.lean) | `proved*` | [C3c](DEVIATIONS.md#c3c). C⁸ in (x,v) with jointly continuous derivatives on [0,1) × ℝ⁶. |
| Continuous time derivative | `Torus.slabSol_hasDerivWithinAt`, `Torus.contDiffOn_one_of_characteristic` | [Torus/Conservation/Continuity](BoltzmannBlowup/Torus/Conservation/Continuity.lean) | `proved*` | [C3c](DEVIATIONS.md#c3c), [B-Regular](DEVIATIONS.md#b-regular). No time derivatives beyond the first are claimed. |
| Pure Z derivatives of every order and smoothness of the density | | | `not formalised` | [C3c](DEVIATIONS.md#c3c). Not used in the proof. |

## §3.4 · The sign at zero velocity

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| The gain at zero velocity is O(ε²) | `Torus.W_le_cubic`, `Torus.gain_origin_le`, `Torus.origin_integral`, `Torus.origin_gain_bound` | [Torus/Construction/Breakdown](BoltzmannBlowup/Torus/Construction/Breakdown.lean), [Torus/Construction/Scalar](BoltzmannBlowup/Torus/Construction/Scalar.lean), [Torus/Construction/Origin](BoltzmannBlowup/Torus/Construction/Origin.lean) | `proved*` | [C3d](DEVIATIONS.md#c3d). Inputs bounded by a multiple of V^{−3}. |
| ρ_f(t,0) → ∞ | `Torus.wholeSpace_le_datum`, `Torus.density_atTop_of_lower`, `Torus.density_tendsto_atTop`, `Torus.slab_density_atTop` | [Torus/Construction/Origin](BoltzmannBlowup/Torus/Construction/Origin.lean), [Torus/Construction/SlabFacts](BoltzmannBlowup/Torus/Construction/SlabFacts.lean) | `proved*` | [C3d](DEVIATIONS.md#c3d). The divergence is inherited from the whole-space critical tail. |
| ∂_t f(t,0,0) → −∞, completing (1.3) | `Torus.collisionRhs_origin_atBot`, `Torus.slabSol_rhs_atBot`, `Torus.focusing_through_one` | [Torus/Construction/Breakdown](BoltzmannBlowup/Torus/Construction/Breakdown.lean), [Torus/Construction/Slab](BoltzmannBlowup/Torus/Construction/Slab.lean), [Torus/Construction/Core](BoltzmannBlowup/Torus/Construction/Core.lean) | `proved*` | [B-Sing](DEVIATIONS.md#b-sing), [E-Sandwich](DEVIATIONS.md#e-sandwich). Every solution of the construction satisfies (1.3). |

## §4.1 · Fourier variables (`sec:trace`)

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| φ_k, ζ and the moving frame | `Torus.Kf`, `Torus.phi`, `Torus.psi`, `Torus.coef`, `Torus.phaseCoeff_eq_phi` | [Torus/Fourier/Variables](BoltzmannBlowup/Torus/Fourier/Variables.lean) | `definition` | [A-Fourier](DEVIATIONS.md#a-fourier). The phase coefficient of the statement is φ_k(2πη). |
| Bobylev's formula (4.1), `eq:bob` | `Torus.bobylevRhs`, `Torus.fourierBobylev_velocity`, `Torus.fourierBobylev_core`, `Torus.fourierBobylev_psi_source`, `Torus.psi_source` | [Torus/Fourier/Variables](BoltzmannBlowup/Torus/Fourier/Variables.lean), [Torus/Fourier/BobylevSphere](BoltzmannBlowup/Torus/Fourier/BobylevSphere.lean), [Torus/Fourier/BobylevSlice](BoltzmannBlowup/Torus/Fourier/BobylevSlice.lean), [Torus/Fourier/BobylevSource](BoltzmannBlowup/Torus/Fourier/BobylevSource.lean), [Torus/Fourier/BobylevInput](BoltzmannBlowup/Torus/Fourier/BobylevInput.lean) | `proved*` | [C4b](DEVIATIONS.md#c4b). Used in integrated form along free lines. |
| Justification of the convolutions | `Torus.fourierBobylevQ_lintegral_le`, `Torus.fourierBobylev_torus_hasSum` | [Torus/Fourier/BobylevSlice](BoltzmannBlowup/Torus/Fourier/BobylevSlice.lean), [Torus/Fourier/BobylevSource](BoltzmannBlowup/Torus/Fourier/BobylevSource.lean), [Torus/Fourier/ProductCoeff](BoltzmannBlowup/Torus/Fourier/ProductCoeff.lean) | `proved` | The time majorant is C K² on [0,2]. |
| Sequences (4.2), `eq:sequences` | `Torus.nk`, `Torus.Lk`, `Torus.Rk`, `Torus.bk`, `Torus.ck`, `Torus.dk`, `Torus.ek`, `Torus.freqLines_dk_eq` | [Torus/Fourier/Variables](BoltzmannBlowup/Torus/Fourier/Variables.lean), [Torus/Fourier/LinesSequence](BoltzmannBlowup/Torus/Fourier/LinesSequence.lean) | `definition` | Closed forms d_k = n_k^{−11/2} L_k^{−67/80} and e_k = n_k^{−21/4} L_k^{−129/160}. |
| Fourier estimates (4.3), `eq:four` | `Torus.Dominates`, `Torus.MajorantBounds`, `Torus.FourierBounds`, `Torus.slab_fourierBounds` | [Torus/Fourier/Variables](BoltzmannBlowup/Torus/Fourier/Variables.lean), [Torus/Fourier/Estimates](BoltzmannBlowup/Torus/Fourier/Estimates.lean) | `proved*` | [C4a](DEVIATIONS.md#c4a). Measurable majorants replace the supremum over t. |
| The free term (4.4), `eq:initfour` | `Torus.fourierFree_amp_deriv_le`, `Torus.free_decay`, `Torus.free_fourierBounds` | [Torus/Fourier/FreeSymbol](BoltzmannBlowup/Torus/Fourier/FreeSymbol.lean), [Torus/Fourier/Free](BoltzmannBlowup/Torus/Fourier/Free.lean) | `proved*` | [C4c](DEVIATIONS.md#c4c). N = 6. |

## §4.2 · The weighted supremum

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Spherical and time integrals | `Torus.fourierBobylev_peetre`, `Torus.fourierBobylev_sphere_le` | [Torus/Fourier/WeightedSup](BoltzmannBlowup/Torus/Fourier/WeightedSup.lean) | `proved` | A sphere meets a ball of radius r in area at most C r². |
| Convolution bound (4.5), `eq:conv` | `Torus.fourierBobylev_conv` | [Torus/Fourier/WeightedSup](BoltzmannBlowup/Torus/Fourier/WeightedSup.lean) | `proved` | Split at abs(j) = abs(k)/2 and 2 abs(k). |
| The bilinear estimate with factor C√h | `Torus.fourierBobylev_bilinear_sup`, `Torus.bilinear_sup` | [Torus/Fourier/WeightedSup](BoltzmannBlowup/Torus/Fourier/WeightedSup.lean), [Torus/Fourier/BobylevInput](BoltzmannBlowup/Torus/Fourier/BobylevInput.lean) | `proved` | Any time interval of length 0 < h ≤ 2. |

## §4.3 · Lines and planes in frequency space

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Time integral of the density mode (4.6), `eq:time` | `Torus.freqLines_loss_time` | [Torus/Fourier/LinesPair](BoltzmannBlowup/Torus/Fourier/LinesPair.lean), [Torus/Losses/SignExpansion](BoltzmannBlowup/Torus/Losses/SignExpansion.lean) | `proved` | The supremum bound covers j = 0. |
| Projected angular average | `Torus.reflection_scattering_le`, `Torus.reflection_freqLines`, `Torus.freqLines_reflection_le` | [Torus/Fourier/Reflection](BoltzmannBlowup/Torus/Fourier/Reflection.lean), [Torus/Fourier/LinesGeometry](BoltzmannBlowup/Torus/Fourier/LinesGeometry.lean) | `proved*` | [C4d](DEVIATIONS.md#c4d). An inequality with density two suffices. |
| Line, volume and L² estimates for the source | `Torus.freqLines_H_line`, `Torus.freqLines_H_l1`, `Torus.freqLines_H_l2`, `Torus.freqLines_conv`, `Torus.freqLines_main`, `Torus.bilinear_lines` | [Torus/Fourier/LinesPair](BoltzmannBlowup/Torus/Fourier/LinesPair.lean), [Torus/Fourier/LinesSequence](BoltzmannBlowup/Torus/Fourier/LinesSequence.lean), [Torus/Fourier/LinesSum](BoltzmannBlowup/Torus/Fourier/LinesSum.lean), [Torus/Fourier/LinesInput](BoltzmannBlowup/Torus/Fourier/LinesInput.lean) | `proved*` | [C4d](DEVIATIONS.md#c4d). The planes sweep the volume with Jacobian abs(K_p·ω). |
| Strict improvement of the gain in volume | `Torus.volGain_gain_volume` | [Torus/Losses/VolumeGain](BoltzmannBlowup/Torus/Losses/VolumeGain.lean) | `proved*` | [C4d](DEVIATIONS.md#c4d). The factor n_k^{−3/10} over d_k. |
| Closing the iteration and the limit | `Torus.sourceMajorant_bounds`, `Torus.fourierBounds_of_tendsto`, `Torus.slab_fourierBounds` | [Torus/Fourier/Estimates](BoltzmannBlowup/Torus/Fourier/Estimates.lean) | `proved*` | [C4d](DEVIATIONS.md#c4d). M_{n+1} ≤ C₀ + CεM_n², then Fatou's lemma. |

## §4.4 · The two Sobolev thresholds

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Continuity in H^{15/4} | `Torus.lattice_sums_sobolev`, `Torus.sobolev_lt_top_of_fourierBounds`, `Torus.endpoint_L1_tendsto`, `Torus.endpoint_phaseCoeff_continuous`, `Torus.endpoint_slab_sobolev_continuous` | [Torus/Fourier/Sobolev](BoltzmannBlowup/Torus/Fourier/Sobolev.lean), [Torus/Fourier/SobolevContinuity](BoltzmannBlowup/Torus/Fourier/SobolevContinuity.lean) | `proved*` | [C4e](DEVIATIONS.md#c4e). The logarithmic power −129/80. |
| Velocity Fourier inversion abs(g_k(t,v)) ≲ d_k | `Torus.xCoeff_bound_of_fourierBounds`, `Torus.slab_xCoeff_bound` | [Torus/Fourier/Inversion](BoltzmannBlowup/Torus/Fourier/Inversion.lean), [Torus/Fourier/Endpoints](BoltzmannBlowup/Torus/Fourier/Endpoints.lean) | `proved` | Continuity identifies the representatives. |
| Local continuity in H⁴ | `Torus.phaseCutoff_chi`, `Torus.phaseCutoff_wk_dk_summable`, `Torus.phaseCutoff_phaseCoeff_mul_le`, `Torus.phaseCutoff_E3`, `Torus.endpoint_slab_cutoff_sobolev` | [Torus/Fourier/Cutoff](BoltzmannBlowup/Torus/Fourier/Cutoff.lean), [Torus/Fourier/CutoffBase](BoltzmannBlowup/Torus/Fourier/CutoffBase.lean), [Torus/Fourier/CutoffProduct](BoltzmannBlowup/Torus/Fourier/CutoffProduct.lean), [Torus/Fourier/CutoffTail](BoltzmannBlowup/Torus/Fourier/CutoffTail.lean), [Torus/Fourier/LocalEndpoint](BoltzmannBlowup/Torus/Fourier/LocalEndpoint.lean) | `proved*` | [C4f](DEVIATIONS.md#c4f). The logarithmic exponent −67/40. |
| The Hölder endpoint | `Torus.endpoint_lattice_holder`, `Torus.endpoint_fourier_series`, `Torus.endpoint_holder_of_coeff`, `Torus.loss_C2` | [Torus/Fourier/HolderLattice](BoltzmannBlowup/Torus/Fourier/HolderLattice.lean), [Torus/Fourier/HolderEndpoint](BoltzmannBlowup/Torus/Fourier/HolderEndpoint.lean), [Torus/Losses/C2](BoltzmannBlowup/Torus/Losses/C2.lean) | `proved*` | [C4f](DEVIATIONS.md#c4f). The modulus of D²g is O(h^{1/2}) uniformly in velocity. |
| The converse global assertion for s > 15/4 | | | `not formalised` | [D-Remarks](DEVIATIONS.md#d-remarks). |

## §4.5 · The leading spatial singularity

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| F_k and J_j | `Torus.amp`, `Torus.leadSignJ`, `Torus.leadSign_J_bounds` | [Torus/Datum/Symbol](BoltzmannBlowup/Torus/Datum/Symbol.lean), [Torus/Losses/SignInput](BoltzmannBlowup/Torus/Losses/SignInput.lean), [Torus/Losses/SignSequence](BoltzmannBlowup/Torus/Losses/SignSequence.lean) | `definition` | abs(J_j) ≲ b_j, and deleting [0,τ] costs at most Cτb_j. |
| Leading term (4.7), `eq:leading` | `Torus.LeadSignSetting`, `Torus.leadSign_expansion` | [Torus/Losses/SignExpansion](BoltzmannBlowup/Torus/Losses/SignExpansion.lean) | `proved*` | [C4h](DEVIATIONS.md#c4h). Both loss factors are replaced by their free values. |
| Slice bound (4.8), `eq:slice` | `Torus.lossSlice_gauss_G`, `Torus.lossSlice_trunc`, `Torus.lossSlice_plane_lower`, `Torus.lossSlice_main`, `Torus.leadSign_slice` | [Torus/Losses/Slice](BoltzmannBlowup/Torus/Losses/Slice.lean), [Torus/Losses/SignInput](BoltzmannBlowup/Torus/Losses/SignInput.lean) | `proved*` | [C4g](DEVIATIONS.md#c4g). A Gaussian regularisation replaces one-dimensional Fourier inversion. |
| Sign (4.9), `eq:sign` | `Torus.LossGapSign`, `Torus.loss_sign` | [Torus/Losses/Leading](BoltzmannBlowup/Torus/Losses/Leading.lean), [Torus/Losses/Sign](BoltzmannBlowup/Torus/Losses/Sign.lean) | `proved*` | [C4h](DEVIATIONS.md#c4h). The time condition is stated for each mode. |
| Localisation by a multiplier | `Torus.lossFourth`, `Torus.lossStep`, `Torus.lossM`, `Torus.loss_char_fourth`, `Torus.loss_stencil_lower`, `Torus.loss_sign_sum` | [Torus/Losses/Base](BoltzmannBlowup/Torus/Losses/Base.lean), [Torus/Losses/Leading](BoltzmannBlowup/Torus/Losses/Leading.lean) | `proved*` | [C4i](DEVIATIONS.md#c4i). A centred fourth difference of step e₀/(8N). |
| Rates (4.10), `eq:rate` | `Torus.loss_fourth_le_holder`, `Torus.loss_holder_rate`, `Torus.loss_sobolev_rate` | [Torus/Losses/Holder](BoltzmannBlowup/Torus/Losses/Holder.lean), [Torus/Losses/Leading](BoltzmannBlowup/Torus/Losses/Leading.lean) | `proved*` | [C4i](DEVIATIONS.md#c4i). Taylor's formula at v = 0 and Cauchy–Schwarz for 4 < s ≤ 5, then monotonicity in s. |
| (1.4), (1.5) and the values at t = 1 | `Torus.loss_holderNorm_lt_top`, `Torus.loss_slice_bound`, `Torus.slab_losses_of`, `Torus.slab_losses` | [Torus/Losses/Leading](BoltzmannBlowup/Torus/Losses/Leading.lean), [Torus/Losses/Holder](BoltzmannBlowup/Torus/Losses/Holder.lean), [Torus/Losses/FourierSeries](BoltzmannBlowup/Torus/Losses/FourierSeries.lean), [Torus/Losses/Assembly](BoltzmannBlowup/Torus/Losses/Assembly.lean) | `proved*` | [C4i](DEVIATIONS.md#c4i), [B-Holder](DEVIATIONS.md#b-holder), [B-Sobolev](DEVIATIONS.md#b-sobolev). Finiteness before the focus follows from C⁸ regularity. |

## §5.1 · Local extension and a continuation criterion (`sec:global`)

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| (2.4) and (2.6) with K = 1 for t ≥ 2 | `Torus.localPlane_plane_late`, `Torus.localSol_plane_late`, `Torus.localSol_gain_late`, `Torus.localSol_density_late` | [Torus/Global/LocalPlane](BoltzmannBlowup/Torus/Global/LocalPlane.lean), [Torus/Global/LocalGain](BoltzmannBlowup/Torus/Global/LocalGain.lean), [Torus/Global/LocalWeight](BoltzmannBlowup/Torus/Global/LocalWeight.lean) | `proved*` | [C2.2b](DEVIATIONS.md#c2-2b). The same signed centre x + (1 − t)v. |
| Local extension | `Torus.LocalData`, `Torus.localSolution`, `Torus.localSol_fourier`, `Torus.localSol_conserved`, `Torus.localSol_continuous`, `Torus.localSol_entropy_le`, `Torus.local_cauchy_proof` | [Torus/Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean), [Torus/Global/LocalCore](BoltzmannBlowup/Torus/Global/LocalCore.lean), [Torus/Global/LocalFourier](BoltzmannBlowup/Torus/Global/LocalFourier.lean), [Torus/Global/LocalConservation](BoltzmannBlowup/Torus/Global/LocalConservation.lean), [Torus/Global/LocalContinuity](BoltzmannBlowup/Torus/Global/LocalContinuity.lean), [Torus/Global/LocalEntropy](BoltzmannBlowup/Torus/Global/LocalEntropy.lean), [Torus/Global/Local](BoltzmannBlowup/Torus/Global/Local.lean) | `proved*` | [C5a](DEVIATIONS.md#c5a). Rescaling to the iteration on [0,2]. |
| Density bound and the two Gronwall bounds | `Torus.gronwall_density_bound`, `Torus.gronwall_gain_b`, `Torus.gronwall_gain_W`, `Torus.apriori_weighted` | [Torus/Global/WeightedDensity](BoltzmannBlowup/Torus/Global/WeightedDensity.lean), [Torus/Global/WeightedGain](BoltzmannBlowup/Torus/Global/WeightedGain.lean), [Torus/Global/Weighted](BoltzmannBlowup/Torus/Global/Weighted.lean) | `proved*` | [C5c](DEVIATIONS.md#c5c). The first weight is V^{−3}. |
| The statements of §5 | `Torus.LocalCauchyStatement`, `Torus.APrioriStatement`, `Torus.localCauchyStatement`, `Torus.aPrioriStatement` | [Torus/Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean), [Torus/Global/Main](BoltzmannBlowup/Torus/Global/Main.lean) | `proved` | The local extension and the a priori bounds as propositions, proved unconditionally. |
| No finite maximal time | `Torus.exists_chain`, `Torus.continuation_of_chain`, `Torus.cauchy_from_two`, `Torus.global_continuation` | [Torus/Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean) | `proved*` | [C5b](DEVIATIONS.md#c5b), [E-Lines](DEVIATIONS.md#e-lines). Steps of uniform length replace the maximal time. |

## §5.2 · The spatial average

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Damping of the zero mode | `Torus.aprioriMass`, `Torus.bobylev_duhamel`, `Torus.bobylev_zero_rest`, `Torus.bobylev_exp_lintegral`, `Torus.apriori_zero_duhamel` | [Torus/Global/APrioriBase](BoltzmannBlowup/Torus/Global/APrioriBase.lean), [Torus/Global/Bobylev](BoltzmannBlowup/Torus/Global/Bobylev.lean), [Torus/Global/ZeroMode](BoltzmannBlowup/Torus/Global/ZeroMode.lean), [Torus/Global/ZeroDuhamel](BoltzmannBlowup/Torus/Global/ZeroDuhamel.lean) | `proved` | The time kernel has mass at most 1/m. |
| The characteristic function estimate | `Torus.char_volume_le`, `Torus.char_core`, `Torus.apriori_char_fn` | [Torus/Global/CharFunction](BoltzmannBlowup/Torus/Global/CharFunction.lean) | `proved*` | [C5d](DEVIATIONS.md#c5d). θ < 1 independent of time and amplitude. |
| A_a ≤ C(M) and A₆ ≤ C(M) | `Torus.bobylev_zero_gain`, `Torus.apriori_zero_bound` | [Torus/Global/ZeroMode](BoltzmannBlowup/Torus/Global/ZeroMode.lean), [Torus/Global/APriori](BoltzmannBlowup/Torus/Global/APriori.lean) | `proved*` | [C5d](DEVIATIONS.md#c5d). Absorption at a small exponent, then at exponent six. |

## §5.3 · Non-zero spatial modes

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| Time integrals on the half-line | `Torus.bobylev_halfline` | [Torus/Global/SupGain](BoltzmannBlowup/Torus/Global/SupGain.lean), [Torus/Global/BilinearHalfLine](BoltzmannBlowup/Torus/Global/BilinearHalfLine.lean) | `proved` | O(1/abs(k)) on the whole half-line. |
| The uniform Fourier estimate | `Torus.apriori_nonzero`, `Torus.apriori_increment`, `Torus.apriori_bootstrap`, `Torus.a_priori_proof` | [Torus/Global/Nonzero](BoltzmannBlowup/Torus/Global/Nonzero.lean), [Torus/Global/Increment](BoltzmannBlowup/Torus/Global/Increment.lean), [Torus/Global/APriori](BoltzmannBlowup/Torus/Global/APriori.lean) | `proved*` | [C5b](DEVIATIONS.md#c5b). A bootstrap over time steps replaces the continuity of the running supremum. |
| ∫₀^∞ ‖ρ_g − m‖_∞ dt ≲ 1 and Fourier inversion of the gain | `Torus.bobylevSup_density_slice`, `Torus.BobylevSupSlice.gain_coef_L1`, `Torus.BobylevSupSlice.gain_inversion`, `Torus.bobylev_gain_bound` | [Torus/Global/SupGain](BoltzmannBlowup/Torus/Global/SupGain.lean), [Torus/Global/DensityMass](BoltzmannBlowup/Torus/Global/DensityMass.lean), [Torus/Global/GainCoefficients](BoltzmannBlowup/Torus/Global/GainCoefficients.lean), [Torus/Global/GainInversion](BoltzmannBlowup/Torus/Global/GainInversion.lean), [Torus/Global/SupTools](BoltzmannBlowup/Torus/Global/SupTools.lean) | `proved*` | [C5e](DEVIATIONS.md#c5e). Every pointwise bound holds without continuity of the gain or the density. |
| The uniform bound sup f ≲ ε | `Torus.apriori_sup` | [Torus/Global/Sup](BoltzmannBlowup/Torus/Global/Sup.lean) | `proved*` | [C5e](DEVIATIONS.md#c5e). Variation of constants with the damping e^{−εm(t−s)}. |

## Supplementary results

| Source | Lean declaration(s) | File | Status | Notes |
|---|---|---|---|---|
| The input of §5 from §§2–4 | `Torus.SlabFacts`, `Torus.FourierUniform`, `Torus.fourier_uniform`, `Torus.slabFacts_of_fourier` | [Torus/Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean), [Torus/Fourier/TimeTwo](BoltzmannBlowup/Torus/Fourier/TimeTwo.lean), [Torus/Construction/Facts](BoltzmannBlowup/Torus/Construction/Facts.lean) | `proved` | The Fourier bound at time two is uniform in small amplitudes. |
| Gluing the slab solution and its continuation | `Torus.MildLine.glue`, `Torus.glued`, `Torus.global_continuation` | [Torus/Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean) | `proved*` | [E-Lines](DEVIATIONS.md#e-lines). The integrated equation holds on every line for all times. |
| Compatibility of the standalone definitions | `torusChallenge_initialDatum_eq`, `torusChallenge_collisionAt`, `torusChallenge_mildLine_iff`, `torusChallenge_conservativeMild_iff`, `torusChallenge_cutoff_iff` | [TorusChallenge/Main](BoltzmannBlowup/TorusChallenge/Main.lean) | `proved*` | [B-Challenge](DEVIATIONS.md#b-challenge). Equivalence in both directions for arbitrary densities. |
| Witnesses for the hypotheses of the standalone statement | `torusChallenge_exists_cutoff`, `torusChallenge_solution_conservativeMild`, `torusChallenge_initialDatum_pos` | [TorusChallenge/Nonvacuity](BoltzmannBlowup/TorusChallenge/Nonvacuity.lean) | `proved` | A cutoff exists, the comparison class is nonempty and the lattice sum converges. |
