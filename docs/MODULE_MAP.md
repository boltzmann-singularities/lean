# Module map

## Shape of the proof

Theorem 1 and Remarks 2–3 use one solution operator and one smallness
threshold. The combined result is `theorem_one_and_remarks` in
[`RemarkThree`](#topic-root). The arrows show mathematical dependencies.
Each source file lists its direct imports.
The tables follow the introduction (`sec:intro`, §1) and the proof
(`sec:proof`, §2). For individual statements and equivalences, see the
[correspondence tables](../CORRESPONDENCE.md) and [deviation log](../DEVIATIONS.md).

```mermaid
flowchart TD
  init["Initial data and decay · §2.1"] --> iter["Global mild fixed point · §2.3"]
  lines["Collision geometry and line estimates · §2.2"] --> iter
  iter --> cons["Moments and conservation · §2.3"]
  cons --> uniq["Uniqueness before focusing · §2.4"]
  iter --> reg["Smoothness before focusing · §2.5"]
  reg --> phase["Phase Sobolev continuity · §2.5"]
  init --> phase
  iter --> focus["Limits at the origin · §2.6"]
  iter --> rem["Tail recursion · §2.6"]
  rem --> rays["Moving frequency profile · §2.7"]
  rays --> diff["Two-time spatial difference · §2.8"]
  reg --> diff
  diff --> loss["Mixed norms and endpoint examples · §2.8"]
  phase --> loss
  uniq --> main["Theorem 1 and Remark 2"]
  focus --> main
  diff --> main
  loss --> main
```

Remark 3 (`rem:schwartz`) applies the same iteration to all nonnegative
continuous data under the Gaussian envelope. Section 2.9 (`sec:schwartz`)
also uses the mixed norm loss from Remark 2.

```mermaid
flowchart TD
  sol["Positive iteration · §2.3"] --> moment["Supremum moment · (1.5)"]
  moment --> criterion["Frequency criterion"]
  interp["Interpolation on unit balls"] --> smooth["Global smoothness for Schwartz data"]
  sol --> smooth
  moment --> smooth
  cut["Gaussian truncations"] --> initial["Uniform initial norm · (1.6)"]
  cut --> rate["Derivative at the focus · (1.6)"]
  moment --> rate
  sol --> conv["Convergence of truncated solutions"]
  cut --> conv
  conv --> mixed["Large finite local mixed norms"]
  loss["Mixed norm loss · Remark 2"] --> mixed
  smooth --> mixed
  smooth --> rem["Remark 3"]
  criterion --> rem
  initial --> rem
  rate --> rem
  mixed --> rem
  rem --> all["Theorem 1 and Remarks 2–3"]
  main["Theorem 1 and Remark 2"] --> all
  all --> compared["ChallengeStatement.Main and Solution"]
```

## Reading the library

The tables cover the **313** mathematical and statement modules in
[`BoltzmannBlowup`](../BoltzmannBlowup.lean). The axiom audit appears
separately under [verification](#topic-verification). Within each topic
the modules are listed in dependency order. The right column gives
one declaration from each file. Names omit the common prefix
`BoltzmannBlowup.` or, for the standalone definitions,
`BoltzmannBlowupChallenge.`.

- [§1 · Statements, parameters and the solution](#topic-root)
- [§1.1 · Collision geometry](#topic-collision)
- [§1.1 · Nikol’skii’s compression](#topic-compression)
- [§§1.2–1.3 and 2.1 · Initial data](#topic-data)
- [§2.2 · Estimates on free lines](#topic-characteristics)
- [§2.3 · Positive iteration](#topic-mild)
- [§2.3 · Moments and conservation](#topic-conservation)
- [§2.4 · Uniqueness before focusing](#topic-comparison)
- [§2.5 · Differentiating the solution before focusing](#topic-regularity)
- [§2.5 · Signed iteration and the exact weights](#topic-signed)
- [§§2.1 and 2.5 · Phase Sobolev continuity](#topic-phase)
- [§2.6 · Breakdown at the origin](#topic-singularity)
- [§2.6 · The high-speed remainder](#topic-remainder)
- [§2.7 · The leading frequency profile](#topic-profile)
- [§2.8 · Differences and the spatial obstruction](#topic-spatial)
- [Remark 2 and §2.8 · Mixed norms](#topic-sobolev)
- [Remark 3 and §2.9 · Supremum moments](#topic-moment)
- [Remark 3 and §2.9 · Frequency criterion](#topic-criterion)
- [Remark 3 and §2.9 · Smoothness for Schwartz data](#topic-schwartz)
- [Remark 3 · Critical velocity norm criterion](#topic-continuation)
- [Remark 3 and §2.9 · Gaussian truncations](#topic-truncation)
- [The standalone comparison](#topic-challengestatement)
- [Root and verification modules](#topic-verification)

<a id="topic-root"></a>

## §1 · Statements, parameters and the solution

`Conventions` fixes notation for (1.1) (`eq:boltzmann`) and (1.2)
(`eq:datum`). `Main` states Theorem 1 (`theo:main`) and Remark 2
(`rem:sobolev`). For the datum (1.2), `focused k d` is
`solutionFor k (datum k d)`. It is a continuous conservative mild solution
on $[0,\infty)$ and smooth on $[0,1)$. Every nonnegative conservative mild
competitor agrees with it almost everywhere before time one.

`RemarkThree` collects the conclusions for general admissible data and
Gaussian truncations. The theorem `remark_three` chooses the constants
in (1.6) uniformly in the kernel and amplitude.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Conventions`](../BoltzmannBlowup/Conventions.lean) | Data and frequency | `datum` |
| [`BoltzmannBlowup.Parameters`](../BoltzmannBlowup/Parameters.lean) | Critical exponents for all hard potentials | `sobolevIndex` |
| [`BoltzmannBlowup.Main`](../BoltzmannBlowup/Main.lean) | Theorem 1 and Remark 2 | `FocusingStatement` |
| [`BoltzmannBlowup.Focused`](../BoltzmannBlowup/Focused.lean) | The global Picard limit for (1.2) and the clauses of Theorem 1 | `focused` |
| [`BoltzmannBlowup.SmallSolution`](../BoltzmannBlowup/SmallSolution.lean) | Small kinetic energy and small critical Sobolev norm | `small_amplitude` |
| [`BoltzmannBlowup.MainTheorem`](../BoltzmannBlowup/MainTheorem.lean) | Finite-time focusing for the Boltzmann equation | `focusingWithSobolevLoss_holds` |
| [`BoltzmannBlowup.Paper`](../BoltzmannBlowup/Paper.lean) | A common witness for Theorem 1 and Remark 2 | `theorem_one_and_remark_two` |
| [`BoltzmannBlowup.RemarkThree`](../BoltzmannBlowup/RemarkThree.lean) | Theorem 1 and Remarks 2–3 with a common amplitude threshold | `theorem_one_and_remarks` |

<a id="topic-collision"></a>

## §1.1 · Collision geometry

The geometry of the post-collision velocities gives the Gaussian identity used in (2.2). The origin modules also treat the stationary gain needed for (1.3).

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Collision.Geometry`](../BoltzmannBlowup/Collision/Geometry.lean) | Collision geometry and the Gaussian weight | `gain_on_line` |
| [`BoltzmannBlowup.Collision.Origin`](../BoltzmannBlowup/Collision/Origin.lean) | The true gain integral at the focus | `singularity_of_barriers` |
| [`BoltzmannBlowup.Collision.Product`](../BoltzmannBlowup/Collision/Product.lean) | A product majorant for the gain at incoming velocity zero | `gain_integrand_le` |
| [`BoltzmannBlowup.Collision.OriginFrame`](../BoltzmannBlowup/Collision/OriginFrame.lean) | Integrating the stationary gain majorant | `frame_integrals` |
| [`BoltzmannBlowup.Collision.OriginBound`](../BoltzmannBlowup/Collision/OriginBound.lean) | The integrability input for the gain in (1.3) | `breakdown_of_barriers` |
| [`BoltzmannBlowup.Collision.Operator`](../BoltzmannBlowup/Collision/Operator.lean) | The gain on arbitrary velocity slices in (1.1) | `gain_nonneg` |
| [`BoltzmannBlowup.Collision.GainSymmetry`](../BoltzmannBlowup/Collision/GainSymmetry.lean) | Symmetry of the gain in the comparison argument | `gain_comm` |

<a id="topic-compression"></a>

## §1.1 · Nikol’skii’s compression

The local Maxwellian after (1.1) solves free transport. Gain and loss
cancel before time one. Its density grows as $\pi^{3/2}(1-t)^{-3}$,
although the phase function stays smooth through time one. Its total mass
is infinite.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Compression.Maxwellian`](../BoltzmannBlowup/Compression/Maxwellian.lean) | The transported Maxwellian and its smooth phase formula | `compression_transport` |
| [`BoltzmannBlowup.Compression.Density`](../BoltzmannBlowup/Compression/Density.lean) | Density blow-up and infinite total mass | `compression_density_atTop` |
| [`BoltzmannBlowup.Compression.Frequency`](../BoltzmannBlowup/Compression/Frequency.lean) | Integrability of the collision frequency on lines before focusing | `compression_loss_time` |
| [`BoltzmannBlowup.Compression.Equation`](../BoltzmannBlowup/Compression/Equation.lean) | Exact cancellation, the classical equation and the mild identity | `compression_gain_eq_loss` |

<a id="topic-data"></a>

## §§1.2–1.3 and 2.1 · Initial data

The derivative bound (2.1) (`eq:chain`) and Fourier estimates give the
initial phase norm of (1.2).
The logarithmic powers allow finite energy and infinite frequency at the
focus under free transport. Section 1.3 checks the smallness hypotheses
of Chen, Shen and Zhang for $\gamma=0$ and Niesdroy for $\gamma=1$.
As `comparison_frequency_unbounded` shows, free translates can have
both norms small and arbitrarily large frequency at the origin.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Data.Analytic`](../BoltzmannBlowup/Data/Analytic.lean) | Analyticity of the initial density in (1.2) | `datum_spatial_max` |
| [`BoltzmannBlowup.Data.IntegralTest`](../BoltzmannBlowup/Data/IntegralTest.lean) | Integrable borderline tails of the datum | `energy_weight_integrable` |
| [`BoltzmannBlowup.Data.Moments`](../BoltzmannBlowup/Data/Moments.lean) | Mass and both second moments of (1.2) | `initial_moments_integrable` |
| [`BoltzmannBlowup.Data.Chain`](../BoltzmannBlowup/Data/Chain.lean) | The phase derivative estimate (2.1) | `InitialChain.fixed_derivative_bound` |
| [`BoltzmannBlowup.Data.Entropy`](../BoltzmannBlowup/Data/Entropy.lean) | Absolute entropy in §2.3 | `initial_integrals` |
| [`BoltzmannBlowup.Data.Axis`](../BoltzmannBlowup/Data/Axis.lean) | Fourier control by directional derivatives, §2.1 | `axis_energy_integral` |
| [`BoltzmannBlowup.Data.DerivativeNorm`](../BoltzmannBlowup/Data/DerivativeNorm.lean) | Controlling a Sobolev norm by a finite number of derivatives | `derivative_sobolev_bound` |
| [`BoltzmannBlowup.Data.CriticalWeight`](../BoltzmannBlowup/Data/CriticalWeight.lean) | Velocity integral for the fractional Sobolev estimate in §2.1 | `sobolev_weight_integrable` |
| [`BoltzmannBlowup.Data.Fourier`](../BoltzmannBlowup/Data/Fourier.lean) | Spatial Fourier bounds for the sheared datum at varying orders | `sheared_fourier_bound_of_order` |
| [`BoltzmannBlowup.Data.Velocity`](../BoltzmannBlowup/Data/Velocity.lean) | Velocity regularity of the sheared datum | `InitialChain.velocity_derivative_L1` |
| [`BoltzmannBlowup.Data.Sobolev`](../BoltzmannBlowup/Data/Sobolev.lean) | Full phase-space Sobolev regularity of the initial datum | `datum_phase_sobolev` |
| [`BoltzmannBlowup.Data.Decay`](../BoltzmannBlowup/Data/Decay.lean) | Rapid decay in velocity on compact sets of positions | `datum_rapid_decay` |
| [`BoltzmannBlowup.Data.Exclusion`](../BoltzmannBlowup/Data/Exclusion.lean) | Comparison with polynomially weighted data | `datum_weighted_unbounded` |
| [`BoltzmannBlowup.Data.GaussianIntegrals`](../BoltzmannBlowup/Data/GaussianIntegrals.lean) | Gaussian integrals and spatial Sobolev estimates at fixed velocity | `sheared_spatial_slice_bound_of_order` |
| [`BoltzmannBlowup.Data.RadialLimits`](../BoltzmannBlowup/Data/RadialLimits.lean) | Leading radial densities of the frequency and kinetic energy | `datum_energy_radial_limit` |
| [`BoltzmannBlowup.Data.VelocityBounds`](../BoltzmannBlowup/Data/VelocityBounds.lean) | Quantitative velocity regularity of the sheared datum | `sheared_velocity_sobolev_uniform` |
| [`BoltzmannBlowup.Data.VelocitySupremum`](../BoltzmannBlowup/Data/VelocitySupremum.lean) | Comparison with higher velocity weights | `IsMildFixedPoint.critical_supremum_integral` |
| [`BoltzmannBlowup.Data.ComparisonNorms`](../BoltzmannBlowup/Data/ComparisonNorms.lean) | Small $L^2_v H^{3/2}_x$ norm with weight $V^{3/2}$ and small $W^{2,1}_x L^1_v$ norm in §1.3 | `datum_comparison_small` |

<a id="topic-characteristics"></a>

## §2.2 · Estimates on free lines

The translated loss tail (2.3) (`eq:tail`) and angular integrals (2.4)
(`eq:angular`) control both terms in (2.2) (`eq:line`) uniformly over all
finite upper endpoints. Exhaustion gives the estimate on the full
half-line. The high-speed remainder uses the same estimates for small
partner velocities.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Characteristics.Line`](../BoltzmannBlowup/Characteristics/Line.lean) | Integration of a Gaussian along a line, uniformly in the endpoint | `gaussian_line_bound_on` |
| [`BoltzmannBlowup.Characteristics.LossTail`](../BoltzmannBlowup/Characteristics/LossTail.lean) | Uniform tail of the translated loss kernel | `loss_tail` |
| [`BoltzmannBlowup.Characteristics.LossLine`](../BoltzmannBlowup/Characteristics/LossLine.lean) | Integrated loss in (2.2) | `envelope_loss_on_line_on` |
| [`BoltzmannBlowup.Characteristics.Cylinder`](../BoltzmannBlowup/Characteristics/Cylinder.lean) | Volume of the cylinder enclosing the angular ellipsoid | `cylinder_volume` |
| [`BoltzmannBlowup.Characteristics.Polar`](../BoltzmannBlowup/Characteristics/Polar.lean) | Bounding a cubic angular integral by the volume of a region | `polar_integral_le` |
| [`BoltzmannBlowup.Characteristics.Ellipsoid`](../BoltzmannBlowup/Characteristics/Ellipsoid.lean) | The two spherical estimates in (2.4) | `ellipsoid_four` |
| [`BoltzmannBlowup.Characteristics.Outgoing`](../BoltzmannBlowup/Characteristics/Outgoing.lean) | Angular bounds for the actual outgoing velocities | `outgoing_four` |
| [`BoltzmannBlowup.Characteristics.SoftPartner`](../BoltzmannBlowup/Characteristics/SoftPartner.lean) | Partner velocity integration at the constant-kernel endpoint of (2.4) | `soft_partner_small` |
| [`BoltzmannBlowup.Characteristics.HardPartner`](../BoltzmannBlowup/Characteristics/HardPartner.lean) | Partner velocity integration for hard spheres | `hard_partner_small` |
| [`BoltzmannBlowup.Characteristics.AngularWeight`](../BoltzmannBlowup/Characteristics/AngularWeight.lean) | Angular averaging in (2.4) for every admissible γ | `angularWeight_bound` |
| [`BoltzmannBlowup.Characteristics.AngularIntegral`](../BoltzmannBlowup/Characteristics/AngularIntegral.lean) | The uniform and restricted integrals in (2.4) | `angular_integral_small` |
| [`BoltzmannBlowup.Characteristics.GainLine`](../BoltzmannBlowup/Characteristics/GainLine.lean) | Gain integrated along characteristics | `envelope_gain_on_line_on` |
| [`BoltzmannBlowup.Characteristics.GainEstimate`](../BoltzmannBlowup/Characteristics/GainEstimate.lean) | Weighted gain estimates for the mild iteration | `integrated_gain_diff_on` |
| [`BoltzmannBlowup.Characteristics.InstantGain`](../BoltzmannBlowup/Characteristics/InstantGain.lean) | The instantaneous gain estimate in (2.2) | `envelope_gain_instant` |
| [`BoltzmannBlowup.Characteristics.Angular`](../BoltzmannBlowup/Characteristics/Angular.lean) | One-dimensional angular integrals in `eq:angular` | `angular_four` |
| [`BoltzmannBlowup.Characteristics.AngularProfile`](../BoltzmannBlowup/Characteristics/AngularProfile.lean) | The full angular profile bound | `angular_integral_constant_small` |
| [`BoltzmannBlowup.Characteristics.Envelope`](../BoltzmannBlowup/Characteristics/Envelope.lean) | The full integral in (2.2) over all nonnegative times | `envelope_line_integral_Ici` |

<a id="topic-mild"></a>

## §2.3 · Positive iteration

Attenuation preserves positivity. Summable errors give a single fixed
point of (2.5) (`eq:map`) satisfying (2.6) (`eq:bounds`) at every nonnegative
time. `Mild.General` defines `solutionFor` for the data of Remark 3.
The characteristic equation gives the classical equation before time
one. A finite left side of (1.5) also gives the material derivative
through time one.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Mild.Estimates`](../BoltzmannBlowup/Mild/Estimates.lean) | Exponents and iteration estimates | `Estimates.moment_iteration` |
| [`BoltzmannBlowup.Mild.SmallData`](../BoltzmannBlowup/Mild/SmallData.lean) | A common numerical threshold for all kernels | `SmallData.threshold` |
| [`BoltzmannBlowup.Mild.Attenuation`](../BoltzmannBlowup/Mild/Attenuation.lean) | Damping and its Lipschitz bound on finite time intervals | `attenuation_lipschitz_on` |
| [`BoltzmannBlowup.Mild.WeightedIteration`](../BoltzmannBlowup/Mild/WeightedIteration.lean) | The pointwise weighted iteration for (2.5) | `weighted_iteration` |
| [`BoltzmannBlowup.Mild.Bounds`](../BoltzmannBlowup/Mild/Bounds.lean) | Pointwise and integral bounds on the positive ball | `GasBall.loss_product_integrable_on` |
| [`BoltzmannBlowup.Mild.Map`](../BoltzmannBlowup/Mild/Map.lean) | Contraction of the positive mild map (2.5) on the half-line | `positiveMap_contract` |
| [`BoltzmannBlowup.Mild.General`](../BoltzmannBlowup/Mild/General.lean) | Picard limit and uniform error for all admissible continuous data | `AdmissibleDatum.solution` |
| [`BoltzmannBlowup.Mild.Scalar`](../BoltzmannBlowup/Mild/Scalar.lean) | From a damped integral to the characteristic equation | `scalar_mild_equation` |
| [`BoltzmannBlowup.Mild.Equation`](../BoltzmannBlowup/Mild/Equation.lean) | The integrated equation on every line for all nonnegative times | `IsMildFixedPoint.equation_initial_global` |
| [`BoltzmannBlowup.Mild.Collision`](../BoltzmannBlowup/Mild/Collision.lean) | Continuity of collisions away from the exceptional time | `GasBall.gain_tendsto` |
| [`BoltzmannBlowup.Mild.Time`](../BoltzmannBlowup/Mild/Time.lean) | Time domination and continuity through the focus | `GasBall.integratedGain_tendsto` |
| [`BoltzmannBlowup.Mild.Continuity`](../BoltzmannBlowup/Mild/Continuity.lean) | Joint continuity through the focus and the characteristic derivative before it | `IsMildFixedPoint.continuousOn_global` |
| [`BoltzmannBlowup.Mild.Classical`](../BoltzmannBlowup/Mild/Classical.lean) | Classical Boltzmann equation before focusing, including the right derivative at zero | `IsMildFixedPoint.pde` |
| [`BoltzmannBlowup.Mild.Characteristic`](../BoltzmannBlowup/Mild/Characteristic.lean) | The mild identity on every characteristic and every finite interval | `IsMildFixedPoint.characteristic_global` |
| [`BoltzmannBlowup.Mild.Log`](../BoltzmannBlowup/Mild/Log.lean) | Logarithmic bound near focusing and decay away from it | `envelope_loss_far` |
| [`BoltzmannBlowup.Mild.Supremum`](../BoltzmannBlowup/Mild/Supremum.lean) | Contraction in the weighted supremum on the half-line | `mildMap_weightedSup_lipschitz` |
| [`BoltzmannBlowup.Mild.FiniteMoment`](../BoltzmannBlowup/Mild/FiniteMoment.lean) | The material derivative at all times under the finite moment condition of Remark 3 | `IsPositiveSolution.derivWithin_of_moment` |

<a id="topic-conservation"></a>

## §2.3 · Moments and conservation

Polar coordinates pair incoming and outgoing directions. The transported
weight controls the supremum along each free line over all nonnegative
times. Absolute convergence justifies the signed moment identities.
Conservation holds on every finite interval, including those containing
the focusing time.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Conservation.Polar`](../BoltzmannBlowup/Conservation/Polar.lean) | Replacing the incoming relative direction in §2.3 | `lintegral_scattering_radial` |
| [`BoltzmannBlowup.Conservation.Transport`](../BoltzmannBlowup/Conservation/Transport.lean) | Transport and the conserved quantities of Theorem 1 | `lintegral_flight_shear` |
| [`BoltzmannBlowup.Conservation.Rate`](../BoltzmannBlowup/Conservation/Rate.lean) | Convergence rate of the positive iteration | `IsMildFixedPoint.picard_gap` |
| [`BoltzmannBlowup.Conservation.Exchange`](../BoltzmannBlowup/Conservation/Exchange.lean) | Centre of mass and relative velocity in §2.3 | `lintegral_collision_exchange` |
| [`BoltzmannBlowup.Conservation.Invariant`](../BoltzmannBlowup/Conservation/Invariant.lean) | Symmetrising the collision integral in §2.3 | `collision_invariant_lintegral` |
| [`BoltzmannBlowup.Conservation.Balance`](../BoltzmannBlowup/Conservation/Balance.lean) | The weighted collision identity of §§2.3–2.4 | `collision_balance` |
| [`BoltzmannBlowup.Conservation.Line`](../BoltzmannBlowup/Conservation/Line.lean) | Moving the moment integral to free lines | `lintegral_lineMoment` |
| [`BoltzmannBlowup.Conservation.Source`](../BoltzmannBlowup/Conservation/Source.lean) | Equality of the accumulated source moments | `GasBall.line_loss_of_gain` |
| [`BoltzmannBlowup.Conservation.Iteration`](../BoltzmannBlowup/Conservation/Iteration.lean) | Uniform second moments of the Picard iterates | `picard_gain_moment` |
| [`BoltzmannBlowup.Conservation.Limit`](../BoltzmannBlowup/Conservation/Limit.lean) | The gain moment at the fixed point | `IsMildFixedPoint.gain_moment` |
| [`BoltzmannBlowup.Conservation.Law`](../BoltzmannBlowup/Conservation/Law.lean) | Integration of the weighted equation in §2.3 | `IsMildFixedPoint.conserve_invariant` |
| [`BoltzmannBlowup.Conservation.Velocity`](../BoltzmannBlowup/Conservation/Velocity.lean) | Conservation of mass, momentum and kinetic energy on every finite interval | `IsMildFixedPoint.conservativeMildOn_global` |
| [`BoltzmannBlowup.Conservation.Weighted`](../BoltzmannBlowup/Conservation/Weighted.lean) | The weighted conservation law of §2.4 | `Conserved.weighted` |
| [`BoltzmannBlowup.Conservation.Continuation`](../BoltzmannBlowup/Conservation/Continuation.lean) | Conservation, second moments and absolute entropy at every nonnegative time | `IsMildFixedPoint.integrals_global` |
| [`BoltzmannBlowup.Conservation.Vector`](../BoltzmannBlowup/Conservation/Vector.lean) | Conservation of vector momentum at all nonnegative times | `IsMildFixedPoint.vector_momentum_global` |
| [`BoltzmannBlowup.Conservation.Envelope`](../BoltzmannBlowup/Conservation/Envelope.lean) | The weighted supremum and the energy obstruction | `exists_infinite_energy_in_ball` |
| [`BoltzmannBlowup.Conservation.Estimates`](../BoltzmannBlowup/Conservation/Estimates.lean) | Quantitative estimates of the construction and conservation argument | `entropy_negative_part` |
| [`BoltzmannBlowup.Conservation.Spacetime`](../BoltzmannBlowup/Conservation/Spacetime.lean) | Weighted space-time integrability of gain and loss for all nonnegative times | `IsMildFixedPoint.spacetime_collision_integrable_Ici` |
| [`BoltzmannBlowup.Conservation.Supremum`](../BoltzmannBlowup/Conservation/Supremum.lean) | Velocity and position moments of the supremum along free characteristics | `IsMildFixedPoint.supremum_moment` |

<a id="topic-comparison"></a>

## §2.4 · Uniqueness before focusing

Compare the positive parts on a slab ending before one. The modules on representatives show why no joint measurability assumption on a competitor is needed.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Comparison.Data`](../BoltzmannBlowup/Comparison/Data.lean) | Conservative mild solutions of (1.1) | `MildCharacteristic.comparisonLine` |
| [`BoltzmannBlowup.Comparison.RepresentativeData`](../BoltzmannBlowup/Comparison/RepresentativeData.lean) | The class of conservative mild competitors up to null sets | `ConservativeMildOn.toAE` |
| [`BoltzmannBlowup.Comparison.RepresentativeLines`](../BoltzmannBlowup/Comparison/RepresentativeLines.lean) | A single measurable version on almost all characteristics | `AgreeOnLines.conserved` |
| [`BoltzmannBlowup.Comparison.RepresentativeCollision`](../BoltzmannBlowup/Comparison/RepresentativeCollision.lean) | Collision integrals are unchanged by exceptional free lines | `AgreeOnLines.collision_terms` |
| [`BoltzmannBlowup.Comparison.RepresentativeFrequency`](../BoltzmannBlowup/Comparison/RepresentativeFrequency.lean) | The collision frequency is finite on almost every line | `Comparison.frequency_on_lines` |
| [`BoltzmannBlowup.Comparison.RepresentativeGain`](../BoltzmannBlowup/Comparison/RepresentativeGain.lean) | The gain integral is finite on almost every line | `Comparison.gain_on_lines` |
| [`BoltzmannBlowup.Comparison.Weight`](../BoltzmannBlowup/Comparison/Weight.lean) | The weighted collision bound in §2.4 | `Comparison.uniform_velocity_moment` |
| [`BoltzmannBlowup.Comparison.PositivePart`](../BoltzmannBlowup/Comparison/PositivePart.lean) | Positive-part comparison before the focus | `weighted_ae_uniqueness` |
| [`BoltzmannBlowup.Comparison.Calculus`](../BoltzmannBlowup/Comparison/Calculus.lean) | The comparison argument on a characteristic | `comparison_gronwall_integrable` |
| [`BoltzmannBlowup.Comparison.Pointwise`](../BoltzmannBlowup/Comparison/Pointwise.lean) | Comparing the two gases on a line | `Comparison.line_comparison` |
| [`BoltzmannBlowup.Comparison.Balance`](../BoltzmannBlowup/Comparison/Balance.lean) | Weighted cancellation in the comparison | `Comparison.residual_bound` |
| [`BoltzmannBlowup.Comparison.Integral`](../BoltzmannBlowup/Comparison/Integral.lean) | The weighted integral inequality in §2.4 | `Comparison.gap_bound` |
| [`BoltzmannBlowup.Comparison.Unique`](../BoltzmannBlowup/Comparison/Unique.lean) | Uniqueness before focusing | `unique_before_focus` |
| [`BoltzmannBlowup.Comparison.Representative`](../BoltzmannBlowup/Comparison/Representative.lean) | Uniqueness without a representative assumption | `unique_before_focus_ae` |
| [`BoltzmannBlowup.Comparison.Congruence`](../BoltzmannBlowup/Comparison/Congruence.lean) | Changes on space-time null sets in the collision operator | `collision_lines_ae_congr` |
| [`BoltzmannBlowup.Comparison.Expansion`](../BoltzmannBlowup/Comparison/Expansion.lean) | The expanded positive-part estimate in §2.4 | `Comparison.positive_rhs_le_expanded` |
| [`BoltzmannBlowup.Comparison.PhaseBound`](../BoltzmannBlowup/Comparison/PhaseBound.lean) | Phase integrals in the comparison before focusing | `Comparison.comparison_phase` |
| [`BoltzmannBlowup.Comparison.Slab`](../BoltzmannBlowup/Comparison/Slab.lean) | Uniqueness on one closed slab | `IsMildFixedPoint.unique_on_slab_from_zero` |

<a id="topic-regularity"></a>

## §2.5 · Differentiating the solution before focusing

In §2.5 (`sec:regularity`), moving coordinates put both inputs of the
collision integral in the same translation frame. Bounds on differences
imply smoothness. The `Family` modules control mixed space-time derivatives
uniformly in the parameters.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Regularity.Weights`](../BoltzmannBlowup/Regularity/Weights.lean) | Moving coordinates and the weights before focusing | `Regular.Z_shift` |
| [`BoltzmannBlowup.Regularity.Geometry`](../BoltzmannBlowup/Regularity/Geometry.lean) | Geometry of the two terms in the collision operator | `Regular.relative_factor` |
| [`BoltzmannBlowup.Regularity.Product`](../BoltzmannBlowup/Regularity/Product.lean) | The product estimate before the focus | `Regular.product_bound` |
| [`BoltzmannBlowup.Regularity.Data`](../BoltzmannBlowup/Regularity/Data.lean) | Mixed phase differences of the datum | `Regular.datum_diff` |
| [`BoltzmannBlowup.Regularity.Equation`](../BoltzmannBlowup/Regularity/Equation.lean) | The integrated equation in moving coordinates | `Regular.moving_equation` |
| [`BoltzmannBlowup.Regularity.Difference`](../BoltzmannBlowup/Regularity/Difference.lean) | Mixed finite differences and products | `Regular.diff_pair_le` |
| [`BoltzmannBlowup.Regularity.Collision`](../BoltzmannBlowup/Regularity/Collision.lean) | Commuting mixed differences with the collision operator | `Regular.collision_estimate` |
| [`BoltzmannBlowup.Regularity.Volterra`](../BoltzmannBlowup/Regularity/Volterra.lean) | Absorbing the relative speed in time | `Regular.improve_constant` |
| [`BoltzmannBlowup.Regularity.Estimate`](../BoltzmannBlowup/Regularity/Estimate.lean) | Uniform phase estimates for the solution | `Regular.good_all` |
| [`BoltzmannBlowup.Regularity.Remainder`](../BoltzmannBlowup/Regularity/Remainder.lean) | Two-tail phase estimates | `Regular.regular_remainder` |
| [`BoltzmannBlowup.Regularity.PhaseDyadic`](../BoltzmannBlowup/Regularity/PhaseDyadic.lean) | Differentiating by dyadic increments | `Regular.linear_remainder` |
| [`BoltzmannBlowup.Regularity.PhaseDerivative`](../BoltzmannBlowup/Regularity/PhaseDerivative.lean) | The phase derivative from second differences | `Regular.continuous_line_deriv` |
| [`BoltzmannBlowup.Regularity.PhaseSmooth`](../BoltzmannBlowup/Regularity/PhaseSmooth.lean) | Smooth phase dependence from mixed increments | `Regular.phase_diff_smooth` |
| [`BoltzmannBlowup.Regularity.Tame`](../BoltzmannBlowup/Regularity/Tame.lean) | Growth classes for differentiating the equation | `Regular.Tame.scale` |
| [`BoltzmannBlowup.Regularity.TameCollision`](../BoltzmannBlowup/Regularity/TameCollision.lean) | Polynomially weighted collision integrals | `Regular.Tame.bilinear` |
| [`BoltzmannBlowup.Regularity.PartialPhase`](../BoltzmannBlowup/Regularity/PartialPhase.lean) | Continuous phase derivatives along lines | `Regular.phase_differentiable` |
| [`BoltzmannBlowup.Regularity.Lifting`](../BoltzmannBlowup/Regularity/Lifting.lean) | Lifting differentiation under the collision integral | `Regular.Representation.differentiate` |
| [`BoltzmannBlowup.Regularity.Cascade`](../BoltzmannBlowup/Regularity/Cascade.lean) | The family generated by the phase derivatives | `Regular.Cascade.phase_interior` |
| [`BoltzmannBlowup.Regularity.Partial`](../BoltzmannBlowup/Regularity/Partial.lean) | Joint smoothness on the closed pre-focus slab | `Regular.regular_family` |
| [`BoltzmannBlowup.Regularity.TimeShift`](../BoltzmannBlowup/Regularity/TimeShift.lean) | Time differentiation at displaced phase points | `Regular.time_coefficients` |
| [`BoltzmannBlowup.Regularity.TimeCollision`](../BoltzmannBlowup/Regularity/TimeCollision.lean) | Time differentiation of a nested collision | `Regular.TimeMember.collide` |
| [`BoltzmannBlowup.Regularity.TimeFTC`](../BoltzmannBlowup/Regularity/TimeFTC.lean) | Time integration of the differentiated characteristic equation | `Regular.integral_time_deriv` |
| [`BoltzmannBlowup.Regularity.Fixed`](../BoltzmannBlowup/Regularity/Fixed.lean) | Smoothness in the original phase coordinates | `Regular.contDiffOn_of_moving` |
| [`BoltzmannBlowup.Regularity.Solution`](../BoltzmannBlowup/Regularity/Solution.lean) | Joint smoothness before focusing | `Regular.regular_solution` |
| [`BoltzmannBlowup.Regularity.PhaseFrechet`](../BoltzmannBlowup/Regularity/PhaseFrechet.lean) | Continuity of phase derivatives in operator norm | `Regular.phase_frechet_smooth` |
| [`BoltzmannBlowup.Regularity.PhaseResidue`](../BoltzmannBlowup/Regularity/PhaseResidue.lean) | Phase derivatives of the nonlinear correction | `Regular.residue_frechet_smooth` |
| [`BoltzmannBlowup.Regularity.SharpWeights`](../BoltzmannBlowup/Regularity/SharpWeights.lean) | Logarithmic weights in the pre-focus product estimate | `Regular.Split.profile_product` |
| [`BoltzmannBlowup.Regularity.SharpData`](../BoltzmannBlowup/Regularity/SharpData.lean) | Recovering the logarithmic velocity tails | `Regular.sharp_datum` |
| [`BoltzmannBlowup.Regularity.SharpProduct`](../BoltzmannBlowup/Regularity/SharpProduct.lean) | Retaining both profile factors | `Regular.sharp_product` |
| [`BoltzmannBlowup.Regularity.SharpCollision`](../BoltzmannBlowup/Regularity/SharpCollision.lean) | The exact two-tail estimate for mixed collision differences | `Regular.sharp_collision` |
| [`BoltzmannBlowup.Regularity.SharpEstimate`](../BoltzmannBlowup/Regularity/SharpEstimate.lean) | Removing the temporary losses in the phase estimates | `Regular.sharp_collision_all` |
| [`BoltzmannBlowup.Regularity.SharpDerivative`](../BoltzmannBlowup/Regularity/SharpDerivative.lean) | Sharp bounds for phase derivatives | `Regular.collision_derivative` |
| [`BoltzmannBlowup.Regularity.CollisionL2`](../BoltzmannBlowup/Regularity/CollisionL2.lean) | Continuity of the collision derivatives in the square norm | `Regular.collision_derivative_L2` |
| [`BoltzmannBlowup.Regularity.ExactProduct`](../BoltzmannBlowup/Regularity/ExactProduct.lean) | Product estimate with the weights of the paper | `Regular.paper_product` |
| [`BoltzmannBlowup.Regularity.SharpPhysical`](../BoltzmannBlowup/Regularity/SharpPhysical.lean) | Phase derivatives in physical coordinates | `Regular.collision_phase_bound` |
| [`BoltzmannBlowup.Regularity.Mixed`](../BoltzmannBlowup/Regularity/Mixed.lean) | Growth bounds for all mixed space-time derivatives | `Regular.mixed_growth` |
| [`BoltzmannBlowup.Regularity.Family`](../BoltzmannBlowup/Regularity/Family.lean) | Pre-focus mixed derivatives with common constants | `Regular.Uniform.Family` |
| [`BoltzmannBlowup.Regularity.FamilyGrowth`](../BoltzmannBlowup/Regularity/FamilyGrowth.lean) | Uniform polynomial growth of the collision family | `Regular.Uniform.Family.growth` |
| [`BoltzmannBlowup.Regularity.FamilyPhase`](../BoltzmannBlowup/Regularity/FamilyPhase.lean) | Uniform phase differentiation of the collision family | `Regular.Uniform.family_jet_equation` |
| [`BoltzmannBlowup.Regularity.FamilySlab`](../BoltzmannBlowup/Regularity/FamilySlab.lean) | Time and phase derivatives with common expressions | `Regular.Uniform.Family.derivative` |
| [`BoltzmannBlowup.Regularity.FamilyTime`](../BoltzmannBlowup/Regularity/FamilyTime.lean) | Time differentiation with common collision multipliers | `Regular.Uniform.Family.time` |
| [`BoltzmannBlowup.Regularity.FamilyPhysical`](../BoltzmannBlowup/Regularity/FamilyPhysical.lean) | Common bounds for mixed derivatives in physical coordinates | `Regular.Uniform.mixed_growth_uniform` |
| [`BoltzmannBlowup.Regularity.Kernel`](../BoltzmannBlowup/Regularity/Kernel.lean) | The time kernel in the phase estimates | `Regular.paper_kernel` |
| [`BoltzmannBlowup.Regularity.MixedOrder`](../BoltzmannBlowup/Regularity/MixedOrder.lean) | Uniform polynomial bounds for space-time partial derivatives | `Regular.mixed_growth_order` |
| [`BoltzmannBlowup.Regularity.SharpMajorant`](../BoltzmannBlowup/Regularity/SharpMajorant.lean) | Square integrability of the exact collision bound | `Regular.physical_collision_derivative_L2` |

<a id="topic-signed"></a>

## §2.5 · Signed iteration and the exact weights

The undamped iteration converges in the weighted supremum on the
whole half-line. On each interval $[0,T]$ with $T<1$, differentiate
the recursion, absorb the highest-order term by exponential damping
and pass the estimates with the weights of (2.7) (`eq:product`) to the
limit.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Signed.Bounds`](../BoltzmannBlowup/Signed/Bounds.lean) | Uniform estimates for the undamped iterates | `Regular.SignedScheme.good` |
| [`BoltzmannBlowup.Signed.Iteration`](../BoltzmannBlowup/Signed/Iteration.lean) | Weighted uniform convergence of the signed iteration on the half-line | `IsMildFixedPoint.signed_picard_uniform` |
| [`BoltzmannBlowup.Signed.Moving`](../BoltzmannBlowup/Signed/Moving.lean) | The signed recursion in characteristic coordinates | `Regular.signed_picard_continuous` |
| [`BoltzmannBlowup.Signed.Limit`](../BoltzmannBlowup/Signed/Limit.lean) | Uniform convergence and equicontinuity of the mixed phase derivatives | `Regular.phase_diff_uniform` |
| [`BoltzmannBlowup.Signed.Regularity`](../BoltzmannBlowup/Signed/Regularity.lean) | Phase derivatives of the signed iterates | `Regular.signed_time_equicontinuous` |
| [`BoltzmannBlowup.Signed.Equation`](../BoltzmannBlowup/Signed/Equation.lean) | The differentiated signed iteration | `Regular.signed_jet_step` |
| [`BoltzmannBlowup.Signed.Damping`](../BoltzmannBlowup/Signed/Damping.lean) | Uniform estimates for the signed derivative induction | `Regular.paper_sharp` |
| [`BoltzmannBlowup.Signed.Leibniz`](../BoltzmannBlowup/Signed/Leibniz.lean) | Differentiating the relative-velocity integral | `Regular.PhaseJets.collision_le` |
| [`BoltzmannBlowup.Signed.Product`](../BoltzmannBlowup/Signed/Product.lean) | The differentiated product with a common constant for all hard potentials | `Regular.phase_product_bound` |
| [`BoltzmannBlowup.Signed.Uniform`](../BoltzmannBlowup/Signed/Uniform.lean) | Common derivative bounds on the pre-focus slab | `Regular.phase_bound_uniform` |
| [`BoltzmannBlowup.Signed.Tail`](../BoltzmannBlowup/Signed/Tail.lean) | Uniform two-profile estimate for the collision term | `Regular.collision_phase_bound_uniform` |
| [`BoltzmannBlowup.Signed.Physical`](../BoltzmannBlowup/Signed/Physical.lean) | Local convergence in the original phase coordinates | `Regular.signed_physical_derivatives_converge` |

<a id="topic-phase"></a>

## §§2.1 and 2.5 · Phase Sobolev continuity

The full phase norm uses both Fourier variables. Plancherel and finite differences treat the integrated correction. Strong continuity of transport then returns the estimate to physical coordinates.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Phase.Plancherel`](../BoltzmannBlowup/Phase/Plancherel.lean) | Plancherel for classical Fourier integrals | `slice_plancherel` |
| [`BoltzmannBlowup.Phase.Fourier`](../BoltzmannBlowup/Phase/Fourier.lean) | Fourier transforms on phase space | `spatial_to_phase` |
| [`BoltzmannBlowup.Phase.Shear`](../BoltzmannBlowup/Phase/Shear.lean) | Returning from y = x + v to the original coordinates | `phase_shear_sobolev` |
| [`BoltzmannBlowup.Phase.Square`](../BoltzmannBlowup/Phase/Square.lean) | A common square-integrable bound for finite differences | `Regular.SquareBound` |
| [`BoltzmannBlowup.Phase.Uniform`](../BoltzmannBlowup/Phase/Uniform.lean) | Continuity of phase differences on a time slab | `Regular.uniform_diff_integral` |
| [`BoltzmannBlowup.Phase.Euclidean`](../BoltzmannBlowup/Phase/Euclidean.lean) | Phase Fourier integrals on Euclidean six-space | `phase_energy_eq` |
| [`BoltzmannBlowup.Phase.TimeTransport`](../BoltzmannBlowup/Phase/TimeTransport.lean) | Time-dependent transport in phase Sobolev spaces | `IntegrablePhaseSobolev.shear` |
| [`BoltzmannBlowup.Phase.TimeGap`](../BoltzmannBlowup/Phase/TimeGap.lean) | Squared Fourier differences under small shears | `PhaseTime.error_tendsto` |
| [`BoltzmannBlowup.Phase.Linearity`](../BoltzmannBlowup/Phase/Linearity.lean) | Fourier linearity on the integrable phase Sobolev class | `PhaseContinuousOn.add_const` |
| [`BoltzmannBlowup.Phase.DifferenceMultiplier`](../BoltzmannBlowup/Phase/DifferenceMultiplier.lean) | Fourier multipliers of repeated forward differences | `PhaseDifference.mode_integral` |
| [`BoltzmannBlowup.Phase.DifferenceFatou`](../BoltzmannBlowup/Phase/DifferenceFatou.lean) | Passing to the limit in a phase difference bound | `PhaseDifference.direction_bound` |
| [`BoltzmannBlowup.Phase.DifferenceSum`](../BoltzmannBlowup/Phase/DifferenceSum.lean) | Summing the directional estimates | `PhaseDifference.euclidean_bound` |
| [`BoltzmannBlowup.Phase.Difference`](../BoltzmannBlowup/Phase/Difference.lean) | From phase differences to the fractional Sobolev energy | `phase_difference_bound` |
| [`BoltzmannBlowup.Phase.Continuity`](../BoltzmannBlowup/Phase/Continuity.lean) | From uniform difference estimates to Sobolev continuity | `Regular.phase_continuous_of_differences` |
| [`BoltzmannBlowup.Phase.SquareWeight`](../BoltzmannBlowup/Phase/SquareWeight.lean) | An integrable majorant for the pair weight in §2.5 | `Regular.squareBound_of_decay` |
| [`BoltzmannBlowup.Phase.SquareResidue`](../BoltzmannBlowup/Phase/SquareResidue.lean) | Square-integrable phase estimates for the nonlinear correction | `Regular.residue_squareBound` |
| [`BoltzmannBlowup.Phase.Time`](../BoltzmannBlowup/Phase/Time.lean) | Strong continuity of the free shear in Theorem 1 | `PhaseContinuousOn.shear` |
| [`BoltzmannBlowup.Phase.Before`](../BoltzmannBlowup/Phase/Before.lean) | Critical phase regularity before the focus | `IsMildFixedPoint.sobolev_before` |
| [`BoltzmannBlowup.Phase.TransportBound`](../BoltzmannBlowup/Phase/TransportBound.lean) | Free transport on the Fourier side at all real Sobolev orders | `phase_drift_bound` |
| [`BoltzmannBlowup.Phase.Strong`](../BoltzmannBlowup/Phase/Strong.lean) | Strong continuity of free transport at every real Sobolev order | `phaseDrift_strong_continuity` |

<a id="topic-singularity"></a>

## §2.6 · Breakdown at the origin

The lower barrier forces the collision frequency at the origin to
diverge. The gain stays bounded, so the time derivative tends to
negative infinity. These are the two limits in (1.3) (`eq:sing`).

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Singularity.Fatou`](../BoltzmannBlowup/Singularity/Fatou.lean) | Passing a pointwise lower barrier through a velocity integral | `integral_atTop_of_barrier` |
| [`BoltzmannBlowup.Singularity.Shells`](../BoltzmannBlowup/Singularity/Shells.lean) | Dyadic obstruction to integrability | `not_integrable_of_shell_lower` |
| [`BoltzmannBlowup.Singularity.TailBound`](../BoltzmannBlowup/Singularity/TailBound.lean) | Lower bound on a dyadic velocity shell | `shell_lower` |
| [`BoltzmannBlowup.Singularity.Mechanism`](../BoltzmannBlowup/Singularity/Mechanism.lean) | The pointwise breakdown in Theorem 1 | `pointwiseBreakdown_holds` |
| [`BoltzmannBlowup.Singularity.Envelope`](../BoltzmannBlowup/Singularity/Envelope.lean) | Finite collision frequency before focusing | `free_integrable` |
| [`BoltzmannBlowup.Singularity.Origin`](../BoltzmannBlowup/Singularity/Origin.lean) | Pointwise conclusions of Theorem 1 | `breakdown_of_estimates` |
| [`BoltzmannBlowup.Singularity.Density`](../BoltzmannBlowup/Singularity/Density.lean) | Uniform density for strictly positive γ | `hard_density_uniform` |
| [`BoltzmannBlowup.Singularity.Nonlinear`](../BoltzmannBlowup/Singularity/Nonlinear.lean) | Nonlinear pointwise loss of regularity | `exists_mild_singularity` |
| [`BoltzmannBlowup.Singularity.LowerBound`](../BoltzmannBlowup/Singularity/LowerBound.lean) | The lower barrier at the origin | `origin_mass_lower` |
| [`BoltzmannBlowup.Singularity.Focusing`](../BoltzmannBlowup/Singularity/Focusing.lean) | Divergence criterion | `no_eventual_uniform_bound` |
| [`BoltzmannBlowup.Singularity.Rate`](../BoltzmannBlowup/Singularity/Rate.lean) | Divergent radial integral for the stationary frequency | `IsMildFixedPoint.origin_frequency_lower` |

<a id="topic-remainder"></a>

## §2.6 · The high-speed remainder

Split the time integral into the regions of (2.8) and close a recursive bound for the velocity tail.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Remainder.Limit`](../BoltzmannBlowup/Remainder/Limit.lean) | The large-velocity gain remainder | `gain_remainder` |
| [`BoltzmannBlowup.Remainder.Weights`](../BoltzmannBlowup/Remainder/Weights.lean) | The two deflection regions in (2.8), `eq:remainder` | `fast_width_pos` |
| [`BoltzmannBlowup.Remainder.Majorant`](../BoltzmannBlowup/Remainder/Majorant.lean) | An integrable majorant for the three regions in (2.8) | `remainder_weight_integral` |
| [`BoltzmannBlowup.Remainder.Fibre`](../BoltzmannBlowup/Remainder/Fibre.lean) | Fast outgoing velocities on a single time fibre | `fast_fibre_estimate` |
| [`BoltzmannBlowup.Remainder.Recursion`](../BoltzmannBlowup/Remainder/Recursion.lean) | The tail supremum and its time fibres in (2.8) | `IsMildFixedPoint.outgoing_estimate` |
| [`BoltzmannBlowup.Remainder.Decay`](../BoltzmannBlowup/Remainder/Decay.lean) | Uniform decay of the nonlinear gain at high velocity | `IsMildFixedPoint.gain_remainder` |
| [`BoltzmannBlowup.Remainder.RecursionBound`](../BoltzmannBlowup/Remainder/RecursionBound.lean) | The gain supremum and the smallness condition in (2.8) | `IsMildFixedPoint.gainTail_decay_of_small` |

<a id="topic-profile"></a>

## §2.7 · The leading frequency profile

The incoming ray limit depends on whether the kernel is hard-sphere. The angular and radial integrals give the uniform expansion (2.9) for the moving observations.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Profile.FastLoss`](../BoltzmannBlowup/Profile/FastLoss.lean) | The high-speed attenuation in §2.7 for γ < 1 | `attenuation_atTop_of_lt_one` |
| [`BoltzmannBlowup.Profile.GaussianCutoff`](../BoltzmannBlowup/Profile/GaussianCutoff.lean) | Pointwise Gaussian cutoff in (2.9) | `free_ratio_cutoff` |
| [`BoltzmannBlowup.Profile.Cutoff`](../BoltzmannBlowup/Profile/Cutoff.lean) | Rescaled radial integral in `eq:profile` | `cutoff_tendsto` |
| [`BoltzmannBlowup.Profile.Radial`](../BoltzmannBlowup/Profile/Radial.lean) | Radial and angular limits for (2.9) | `free_rescaled_profile_limit` |
| [`BoltzmannBlowup.Profile.Polar`](../BoltzmannBlowup/Profile/Polar.lean) | Logarithmic polar coordinates for the full frequency | `frequency_polar` |
| [`BoltzmannBlowup.Profile.Geometry`](../BoltzmannBlowup/Profile/Geometry.lean) | Moving samples and the Gaussian majorant | `profile_gaussian_bound` |
| [`BoltzmannBlowup.Profile.HardFibre`](../BoltzmannBlowup/Profile/HardFibre.lean) | Partner velocity fibres for the high-speed attenuation | `hardFibre_eq_ray` |
| [`BoltzmannBlowup.Profile.HardRay`](../BoltzmannBlowup/Profile/HardRay.lean) | Dominated convergence at a fixed partner velocity | `hardFibre_tendsto` |
| [`BoltzmannBlowup.Profile.Attenuation`](../BoltzmannBlowup/Profile/Attenuation.lean) | Attenuation on high-speed rays | `attenuation_area_pos` |
| [`BoltzmannBlowup.Profile.Samples`](../BoltzmannBlowup/Profile/Samples.lean) | Pointwise limit of the rescaled nonlinear solution | `profile_ray_term_limit` |
| [`BoltzmannBlowup.Profile.Dominated`](../BoltzmannBlowup/Profile/Dominated.lean) | Integrating the normalised profile | `exterior_frequency_limit` |
| [`BoltzmannBlowup.Profile.Frequency`](../BoltzmannBlowup/Profile/Frequency.lean) | Uniform frequency on the moving slabs | `UniformFrequencyProfile.axis` |
| [`BoltzmannBlowup.Profile.Width`](../BoltzmannBlowup/Profile/Width.lean) | Asymptotics of the incoming width on logarithmic rays | `outer_ray_gaussian_limit` |
| [`BoltzmannBlowup.Profile.RayEstimate`](../BoltzmannBlowup/Profile/RayEstimate.lean) | Truncated attenuation estimates along the incoming ray | `GasBall.ray_integrand_bound` |
| [`BoltzmannBlowup.Profile.Pointwise`](../BoltzmannBlowup/Profile/Pointwise.lean) | Pointwise limits on the moving rays in (2.9) | `IsMildFixedPoint.sample_ray_limit` |
| [`BoltzmannBlowup.Profile.Window`](../BoltzmannBlowup/Profile/Window.lean) | The finite annulus in the proof of (2.9) | `window_rescaling` |
| [`BoltzmannBlowup.Profile.SpeedError`](../BoltzmannBlowup/Profile/SpeedError.lean) | Replacing the relative speed by the radial speed | `GasBall.radial_frequency_error` |
| [`BoltzmannBlowup.Profile.Truncation`](../BoltzmannBlowup/Profile/Truncation.lean) | The two radial cutoffs in (2.9) | `GasBall.truncated_frequency_error` |
| [`BoltzmannBlowup.Profile.Rescaling`](../BoltzmannBlowup/Profile/Rescaling.lean) | The nonlinear frequency limit on the finite annulus | `moving_frequency_limit_via_window` |
| [`BoltzmannBlowup.Profile.SignedRay`](../BoltzmannBlowup/Profile/SignedRay.lean) | Hard-sphere rays for signed inputs and a lower bound for the angular integral | `direction_integral_lower` |
| [`BoltzmannBlowup.Profile.Slab`](../BoltzmannBlowup/Profile/Slab.lean) | Uniform constants on the moving slabs | `IsMildFixedPoint.moving_sample_controls` |

<a id="topic-spatial"></a>

## §2.8 · Differences and the spatial obstruction

Apply the profile on a family of parallel characteristics. A sign
argument between two times gives (2.10) (`eq:difference`). A one-dimensional
mean value estimate detects the unbounded derivative.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Spatial.Difference`](../BoltzmannBlowup/Spatial/Difference.lean) | Spatial differences along the parallel lines in §2 | `endpoint_norm_tendsto` |
| [`BoltzmannBlowup.Spatial.Fourth`](../BoltzmannBlowup/Spatial/Fourth.lean) | The fourth-order spatial difference | `fourth_endpoint` |
| [`BoltzmannBlowup.Spatial.Limit`](../BoltzmannBlowup/Spatial/Limit.lean) | From the parallel lines to unboundedness in §2 | `constant_spatial_unbounded` |
| [`BoltzmannBlowup.Spatial.Expansion`](../BoltzmannBlowup/Spatial/Expansion.lean) | From the limiting profile to the derivative expansion | `parallel_expansion_of_sample_control` |
| [`BoltzmannBlowup.Spatial.Theorem`](../BoltzmannBlowup/Spatial/Theorem.lean) | Spatial derivative breakdown for every hard potential | `spatial_derivative_unbounded` |
| [`BoltzmannBlowup.Spatial.MVT`](../BoltzmannBlowup/Spatial/MVT.lean) | Mean value formula for the spatial differences in (2.10) | `spatial_unbounded_of_smooth` |
| [`BoltzmannBlowup.Spatial.Profile`](../BoltzmannBlowup/Spatial/Profile.lean) | From frequency asymptotics to a spatial singularity | `spatial_unbounded_of_profile` |
| [`BoltzmannBlowup.Spatial.LogDifference`](../BoltzmannBlowup/Spatial/LogDifference.lean) | The full logarithmic estimate for spatial differences | `stencil_endpoint_bound` |
| [`BoltzmannBlowup.Spatial.Stencil`](../BoltzmannBlowup/Spatial/Stencil.lean) | Uniform estimates at the bounded observation velocities | `unit_gain_bound` |
| [`BoltzmannBlowup.Spatial.Application`](../BoltzmannBlowup/Spatial/Application.lean) | From the full frequency profile to the spatial obstruction | `spatial_obstruction_of_profile` |
| [`BoltzmannBlowup.Spatial.Quantitative`](../BoltzmannBlowup/Spatial/Quantitative.lean) | Dependence on the amplitude in (2.10) | `quantitative_difference_of_profile` |
| [`BoltzmannBlowup.Spatial.Solution`](../BoltzmannBlowup/Spatial/Solution.lean) | The frequency profile and spatial blow-up of the mild solution | `quantitative_difference` |
| [`BoltzmannBlowup.Spatial.Slope`](../BoltzmannBlowup/Spatial/Slope.lean) | Constant sign of the difference of derivatives | `IsMildFixedPoint.stencil_derivative_sign` |
| [`BoltzmannBlowup.Spatial.AxisDerivative`](../BoltzmannBlowup/Spatial/AxisDerivative.lean) | Repeated first-coordinate derivatives before focusing | `FocusingSolution.spatial_partial_unbounded` |

<a id="topic-sobolev"></a>

## Remark 2 and §2.8 · Mixed norms

Localise the stencils, estimate a spatial difference by Fourier inversion and integrate in velocity. The resulting two-time bound yields (1.4) and its global version.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Sobolev.Norm`](../BoltzmannBlowup/Sobolev/Norm.lean) | The mixed norm in Remark 2, `eq:sobolev` (1.4) | `spatialEnergy_integrable` |
| [`BoltzmannBlowup.Sobolev.Weight`](../BoltzmannBlowup/Sobolev/Weight.lean) | Cauchy–Schwarz for the spatial estimate in Remark 2 | `weighted_frequency_bound` |
| [`BoltzmannBlowup.Sobolev.Multiplier`](../BoltzmannBlowup/Sobolev/Multiplier.lean) | The multiplier bound in Remark 2, `eq:sobolev` (1.4) | `stepMultiplier_pow_le` |
| [`BoltzmannBlowup.Sobolev.Fourier`](../BoltzmannBlowup/Sobolev/Fourier.lean) | Spatial finite differences by Fourier inversion | `spatial_difference_fourier_bound` |
| [`BoltzmannBlowup.Sobolev.Stencil`](../BoltzmannBlowup/Sobolev/Stencil.lean) | Localisation of the parallel stencils in Remark 2 | `spatial_stencil_bound` |
| [`BoltzmannBlowup.Sobolev.Compact`](../BoltzmannBlowup/Sobolev/Compact.lean) | Finiteness of all local mixed norms in Remark 2 (`eq:sobolev`, (1.4)) | `cutoff_mixed_finite` |
| [`BoltzmannBlowup.Sobolev.Blowup`](../BoltzmannBlowup/Sobolev/Blowup.lean) | Spatial Sobolev blow-up in Remark 2, `eq:sobolev` (1.4) | `spatial_sobolev_breakdown` |
| [`BoltzmannBlowup.Sobolev.Holder`](../BoltzmannBlowup/Sobolev/Holder.lean) | The constant-kernel Hölder conclusion of Remark 2 | `constant_holder_breakdown` |
| [`BoltzmannBlowup.Sobolev.Hard`](../BoltzmannBlowup/Sobolev/Hard.lean) | Arbitrarily small H⁹ data for hard spheres in Remark 2 | `hard_mixed_blowup` |
| [`BoltzmannBlowup.Sobolev.ComplexNorm`](../BoltzmannBlowup/Sobolev/ComplexNorm.lean) | Real parts in the complex mixed Sobolev norm | `mixed_norm_re_le` |
| [`BoltzmannBlowup.Sobolev.Complex`](../BoltzmannBlowup/Sobolev/Complex.lean) | Remark 2 for complex phase cutoffs | `focused_complex_sobolev_loss` |
| [`BoltzmannBlowup.Sobolev.Limits`](../BoltzmannBlowup/Sobolev/Limits.lean) | Limits in Remark 2 | `hard_sphere_small` |
| [`BoltzmannBlowup.Sobolev.Quantitative`](../BoltzmannBlowup/Sobolev/Quantitative.lean) | Quantitative mixed Sobolev loss in Remark 2 | `focused_mixed_endpoint_lower` |
| [`BoltzmannBlowup.Sobolev.ComplexQuantitative`](../BoltzmannBlowup/Sobolev/ComplexQuantitative.lean) | The quantitative mixed Sobolev estimate for complex cutoffs | `focused_complex_mixed_endpoint_lower` |
| [`BoltzmannBlowup.Sobolev.HolderFinite`](../BoltzmannBlowup/Sobolev/HolderFinite.lean) | Finite local Hölder seminorms before focusing | `FocusingSolution.spatial_holder_bounded` |
| [`BoltzmannBlowup.Sobolev.SpatialHolder`](../BoltzmannBlowup/Sobolev/SpatialHolder.lean) | Local Hölder loss for the spatial Hessian | `FocusingSolution.spatial_holder_unbounded` |
| [`BoltzmannBlowup.Sobolev.HolderSeminorm`](../BoltzmannBlowup/Sobolev/HolderSeminorm.lean) | The local spatial Hölder seminorm at zero velocity | `constant_holder_seminorm_loss` |

<a id="topic-moment"></a>

## Remark 3 and §2.9 · Supremum moments

In (1.5) (`eq:moment`) the supremum over time and position comes before
integration in velocity. Integrating one outgoing Gaussian on a free
line introduces a reciprocal chord length. Exchanging the relative
directions and using (2.3) bounds the gain contribution. Fatou’s lemma
then gives the factor two in (1.5), allowing an infinite initial moment.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Moment.Defs`](../BoltzmannBlowup/Moment/Defs.lean) | Spatial and space-time suprema and their extended velocity moments | `supMoment` |
| [`BoltzmannBlowup.Moment.Angular`](../BoltzmannBlowup/Moment/Angular.lean) | Integrability of the reciprocal chord length on the sphere | `lintegral_inv_chord` |
| [`BoltzmannBlowup.Moment.Exchange`](../BoltzmannBlowup/Moment/Exchange.lean) | Exchange of relative directions with the half-angle weight | `lintegral_collision_invChord` |
| [`BoltzmannBlowup.Moment.Kernel`](../BoltzmannBlowup/Moment/Kernel.lean) | The translated loss tail after angular integration | `lintegral_momentKernel` |
| [`BoltzmannBlowup.Moment.Partner`](../BoltzmannBlowup/Moment/Partner.lean) | Integration of the Gaussian at the smaller outgoing velocity | `moment_gaussian_factor` |
| [`BoltzmannBlowup.Moment.Line`](../BoltzmannBlowup/Moment/Line.lean) | A gain bound independent of time and position | `GasBall.integratedGain_moment_le` |
| [`BoltzmannBlowup.Moment.Iteration`](../BoltzmannBlowup/Moment/Iteration.lean) | The moment recurrence and passage to the limit in (1.5) | `AdmissibleDatum.supMoment_le` |

<a id="topic-criterion"></a>

## Remark 3 and §2.9 · Frequency criterion

If $g(-v,v)=\sup_x g(x,v)$ for every $v$, the frequency at the origin
diverges as $t\to1^-$ exactly when the right side of (1.5) is infinite.
For a critical tail with logarithmic exponent $\lambda$ this means
$\lambda\le1$. The examples cover all exponents $\lambda\ge9/10$ allowed
by the envelope. Any extra power of velocity decay gives finite limits
for both quantities in (1.3), even without the maximum assumption.
For the [Gaussian truncations](#topic-truncation), the annulus estimate
gives the frequency lower bound used in (1.6).

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Criterion.LogTail`](../BoltzmannBlowup/Criterion/LogTail.lean) | The logarithmic threshold and the effect of extra velocity decay | `supMoment_eq_top_iff_logTail` |
| [`BoltzmannBlowup.Criterion.Frequency`](../BoltzmannBlowup/Criterion/Frequency.lean) | Fatou’s lemma for the lower barrier and the converse bound from (1.5) | `IsPositiveSolution.frequency_atTop_iff_supMoment` |
| [`BoltzmannBlowup.Criterion.Annulus`](../BoltzmannBlowup/Criterion/Annulus.lean) | Uniform lower bound for the profile integral on a velocity annulus | `profile_annulus_lower` |
| [`BoltzmannBlowup.Criterion.Truncation`](../BoltzmannBlowup/Criterion/Truncation.lean) | Lower bounds for the truncated solutions and their frequency at time one | `truncated_frequency_annulus` |
| [`BoltzmannBlowup.Criterion.Consequences`](../BoltzmannBlowup/Criterion/Consequences.lean) | The criterion for admissible data and the quantitative bound for truncations | `AdmissibleDatum.frequency_atTop_iff_logTail` |
| [`BoltzmannBlowup.Criterion.Examples`](../BoltzmannBlowup/Criterion/Examples.lean) | Admissible logarithmic tails and finite limits in (1.3) under extra decay | `AdmissibleDatum.origin_limits_of_extra_power` |

<a id="topic-schwartz"></a>

## Remark 3 and §2.9 · Smoothness for Schwartz data

Interpolation on unit balls gives weighted derivative bounds on the
initial datum. The proof propagates velocity weights and finite
differences in moving coordinates. The two terms carrying all the
differences have coefficient one, so the smallness threshold is
independent of the order. Rapid decay then permits time differentiation
of the equation through the focus. `schwartz_solution` in `RemarkThree`
combines smoothness with the pointwise collision and transport equations.

`Schwartz.Obstruction` shows why divergence of the frequency for a
Schwartz datum would require growth of an initially finite moment.
For admissible Schwartz data, the solution stays bounded with every
polynomial velocity weight.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Interpolation.Local`](../BoltzmannBlowup/Interpolation/Local.lean) | Interpolation between orders zero and $2n$ on a unit ball | `Interpolation.unit_ball` |
| [`BoltzmannBlowup.Interpolation.Initial`](../BoltzmannBlowup/Interpolation/Initial.lean) | Gaussian bounds with arbitrary velocity weights for initial derivatives and differences | `initial_schwartz_diff` |
| [`BoltzmannBlowup.Schwartz.Line`](../BoltzmannBlowup/Schwartz/Line.lean) | Estimate (2.2) for weaker Gaussian weights in relative velocities | `Schwartz.weight_integral` |
| [`BoltzmannBlowup.Schwartz.Leibniz`](../BoltzmannBlowup/Schwartz/Leibniz.lean) | The two highest-order terms in the finite-difference product rule | `Schwartz.diff_pair_extremes` |
| [`BoltzmannBlowup.Schwartz.Equation`](../BoltzmannBlowup/Schwartz/Equation.lean) | Absorption of the highest-order bounds on complete characteristics | `Schwartz.Solution.absorb` |
| [`BoltzmannBlowup.Schwartz.Weight`](../BoltzmannBlowup/Schwartz/Weight.lean) | Propagation of all polynomial velocity weights | `Schwartz.Solution.velocity` |
| [`BoltzmannBlowup.Schwartz.Translation`](../BoltzmannBlowup/Schwartz/Translation.lean) | Bounds for translated Gaussian weights | `Schwartz.Solution.translated` |
| [`BoltzmannBlowup.Schwartz.Difference`](../BoltzmannBlowup/Schwartz/Difference.lean) | Induction on the order of mixed phase differences | `Schwartz.Solution.differences` |
| [`BoltzmannBlowup.Schwartz.Jets`](../BoltzmannBlowup/Schwartz/Jets.lean) | Rapid decay of all phase derivatives | `Schwartz.Solution.rapid_jets` |
| [`BoltzmannBlowup.Schwartz.Collision`](../BoltzmannBlowup/Schwartz/Collision.lean) | Dominated collision integrals of rapidly decreasing fields | `Schwartz.Rapid.bilinear` |
| [`BoltzmannBlowup.Schwartz.Cascade`](../BoltzmannBlowup/Schwartz/Cascade.lean) | Differentiating the moving equation on finite time intervals | `Schwartz.Solution.moving_smooth` |
| [`BoltzmannBlowup.Schwartz.Smooth`](../BoltzmannBlowup/Schwartz/Smooth.lean) | Joint smoothness for all nonnegative times | `schwartz_smooth` |
| [`BoltzmannBlowup.Schwartz.Obstruction`](../BoltzmannBlowup/Schwartz/Obstruction.lean) | The critical time integral for (1.2) and propagation of higher velocity weights for Schwartz data | `focused_weight_obstruction` |

<a id="topic-continuation"></a>

## Remark 3 · Critical velocity norm criterion

The last paragraph of Remark 3 invokes the criterion of Golding, Henderson
and Silvestre. For the kernels of (1.1), the proof here applies to
nonnegative classical solutions with rapid decay in phase space, uniform
on each $[0,T]$ with $T<1$. A continuous path in the Schwartz space
has this decay. If the frequency diverges as in (1.3), then
$\int_0^1\|V^{3+\gamma}f(t)\|_{L^\infty_{x,v}}\,\mathrm{d}t=\infty$.

The gain estimate splits collisions according to the smaller outgoing
bracket $Z$. For $10nZ<V$ with $n\ge256$, radial integration bounds each
of the two possible slow partner contributions by half the loss at a
maximum of $V^{2n}f$. In the other region, conservation of energy gives
an integrable bound in the rescaled partner velocity $w/V$.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Schwartz.ContinuationDefs`](../BoltzmannBlowup/Schwartz/ContinuationDefs.lean) | Classical solutions before focusing and the required gain bound | `ClassicalBeforeFocus` |
| [`BoltzmannBlowup.Collision.RadialFrame`](../BoltzmannBlowup/Collision/RadialFrame.lean) | Cylindrical integration along a fixed velocity axis | `lintegral_axial` |
| [`BoltzmannBlowup.Collision.RadialSphere`](../BoltzmannBlowup/Collision/RadialSphere.lean) | Uniform distribution of the cosine of the scattering angle | `lintegral_scattering_inner` |
| [`BoltzmannBlowup.Collision.RadialChange`](../BoltzmannBlowup/Collision/RadialChange.lean) | Change of partner velocity and Jacobian at fixed scattering direction | `lintegral_postW_fixed` |
| [`BoltzmannBlowup.Collision.Radial`](../BoltzmannBlowup/Collision/Radial.lean) | Radial integration in the outgoing partner and incoming relative speed | `lintegral_postW_radial` |
| [`BoltzmannBlowup.Collision.SlowPartner`](../BoltzmannBlowup/Collision/SlowPartner.lean) | Pointwise comparison of high velocity weights for a slow outgoing partner | `slow_partner_gain` |
| [`BoltzmannBlowup.Collision.Near`](../BoltzmannBlowup/Collision/Near.lean) | The bound by half the collision frequency for one slow partner | `lintegral_near_partner` |
| [`BoltzmannBlowup.Collision.Far`](../BoltzmannBlowup/Collision/Far.lean) | Uniform integral bound when both outgoing brackets are large | `far_velocity_bound` |
| [`BoltzmannBlowup.Schwartz.ComparisonGain`](../BoltzmannBlowup/Schwartz/ComparisonGain.lean) | Absorption of both slow partner terms by the loss | `continuation_gain` |

For the time evolution, an integrating factor gives a maximum principle
along characteristics. Finiteness of the critical time integral then
propagates every polynomial velocity weight uniformly on $[0,1)$.
The bound for order $4+\gamma$ rules out frequency divergence at the origin.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Schwartz.ContinuationPeak`](../BoltzmannBlowup/Schwartz/ContinuationPeak.lean) | Continuity of the enlarged weighted supremum on compact time intervals | `Continuation.majorant_continuous` |
| [`BoltzmannBlowup.Schwartz.ContinuationPath`](../BoltzmannBlowup/Schwartz/ContinuationPath.lean) | Decay on compact time intervals and absolute convergence of collision integrals for Schwartz paths | `ClassicalBeforeFocus.of_schwartz` |
| [`BoltzmannBlowup.Schwartz.ContinuationDiscount`](../BoltzmannBlowup/Schwartz/ContinuationDiscount.lean) | Integrating factor built from the critical supremum | `Continuation.discount_deriv` |
| [`BoltzmannBlowup.Schwartz.ContinuationMaximum`](../BoltzmannBlowup/Schwartz/ContinuationMaximum.lean) | Maximum principle for the weighted solution along characteristics | `Continuation.weighted_maximum` |
| [`BoltzmannBlowup.Schwartz.Continuation`](../BoltzmannBlowup/Schwartz/Continuation.lean) | Propagation of all polynomial weights from the gain estimate | `continuation_of_gain` |
| [`BoltzmannBlowup.Schwartz.Criterion`](../BoltzmannBlowup/Schwartz/Criterion.lean) | Divergence of the critical time integral with the essential supremum in phase space | `critical_norm_integral_of_frequency` |

<a id="topic-truncation"></a>

## Remark 3 and §2.9 · Gaussian truncations

Multiplication by $e^{-V^2/R^2}$ gives Schwartz data with a uniform
initial phase norm. At the focus the negative time derivative grows at
least as fast as $\varepsilon^2(\log R)^{1/10}$. These are the two bounds
in (1.6) (`eq:truncation`). For each $R\ge2$, `truncatedSolution_smooth`
gives smoothness at every nonnegative time.

Dominated convergence at each Picard step and the uniform contraction
give pointwise convergence to `focused`. The envelope gives strong
$L^2$ convergence at each fixed time. Lower semicontinuity of the mixed
norm transfers (1.4) to the truncated solutions. For each prescribed
bound, one time before the focus works for every sufficiently large $R$.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.Truncation.Datum`](../BoltzmannBlowup/Truncation/Datum.lean) | The Gaussian cutoff, its envelope and the lower bound on the focusing line | `truncatedDatum` |
| [`BoltzmannBlowup.Truncation.Schwartz`](../BoltzmannBlowup/Truncation/Schwartz.lean) | Rapid decay of the truncated data and their derivatives | `truncatedDatum_schwartz` |
| [`BoltzmannBlowup.Truncation.Initial`](../BoltzmannBlowup/Truncation/Initial.lean) | Initial phase norm of (1.2) with a constant uniform in the kernel | `datum_phase_norm_uniform` |
| [`BoltzmannBlowup.Truncation.Fourier`](../BoltzmannBlowup/Truncation/Fourier.lean) | The velocity Gaussian as an average of Fourier translations | `phaseFourier_velocity_gaussian` |
| [`BoltzmannBlowup.Truncation.Average`](../BoltzmannBlowup/Truncation/Average.lean) | Uniform control of the weighted Fourier energy of the average | `gaussian_average_phase_bound` |
| [`BoltzmannBlowup.Truncation.Multiplier`](../BoltzmannBlowup/Truncation/Multiplier.lean) | A uniform phase Sobolev multiplier for orders zero through nine | `IntegrablePhaseSobolev.velocity_gaussian` |
| [`BoltzmannBlowup.Truncation.Sobolev`](../BoltzmannBlowup/Truncation/Sobolev.lean) | The first estimate of (1.6) for the truncated data | `truncatedDatum_phase_bound` |
| [`BoltzmannBlowup.Truncation.Limit`](../BoltzmannBlowup/Truncation/Limit.lean) | Pointwise convergence of the positive iterates and their fixed points | `tendsto_truncated_solution` |
| [`BoltzmannBlowup.Truncation.Derivative`](../BoltzmannBlowup/Truncation/Derivative.lean) | Both estimates of (1.6) with uniform constants | `truncation_estimate` |
| [`BoltzmannBlowup.Truncation.LocalL2`](../BoltzmannBlowup/Truncation/LocalL2.lean) | Global and local $L^2$ convergence on fixed time slices | `tendsto_truncated_solution_L2` |
| [`BoltzmannBlowup.Truncation.LocalEnergy`](../BoltzmannBlowup/Truncation/LocalEnergy.lean) | Lower semicontinuity of the extended mixed norm by spatial Fourier transformation | `eventually_lt_extendedMixedNorm` |
| [`BoltzmannBlowup.Truncation.Local`](../BoltzmannBlowup/Truncation/Local.lean) | Divergence of the supremum of pre-focus mixed norms as the cutoff radius grows | `truncated_mixed_limit` |
| [`BoltzmannBlowup.Truncation.LocalFinite`](../BoltzmannBlowup/Truncation/LocalFinite.lean) | Arbitrarily large finite values of the local mixed norm | `truncated_mixed_large_finite` |

<a id="topic-challengestatement"></a>

## The standalone comparison

`Statement` gives the definitions in `Challenge.lean`. `Schwartz` expresses
Remark 3 with the same solution operator, and `Main` proves the combined
statement in that language. `Nonvacuity` exhibits admissible tests and
checks finiteness of the collision integrals in the uniqueness class.

| Module | Subject | Example declaration |
| --- | --- | --- |
| [`BoltzmannBlowup.ChallengeStatement.Statement`](../BoltzmannBlowup/ChallengeStatement/Statement.lean) | Standalone definitions for Theorem 1 and Remarks 2–3 | `SchwartzConclusion` |
| [`BoltzmannBlowup.ChallengeStatement.Schwartz`](../BoltzmannBlowup/ChallengeStatement/Schwartz.lean) | The general mild solution and the clauses of Remark 3 | `schwartz_statement` |
| [`BoltzmannBlowup.ChallengeStatement.Main`](../BoltzmannBlowup/ChallengeStatement/Main.lean) | Theorem 1 and Remarks 2–3 in the standalone formulation | `challenge_statement` |
| [`BoltzmannBlowup.ChallengeStatement.Nonvacuity`](../BoltzmannBlowup/ChallengeStatement/Nonvacuity.lean) | Witnesses and integrability in Theorem 1 and Remark 2 | `exists_smooth_cutoff` |

<a id="topic-verification"></a>

## Root and verification modules

| Module | Role |
| --- | --- |
| [`BoltzmannBlowup`](../BoltzmannBlowup.lean) | Library entry point |
| [`Challenge`](../Challenge.lean) | Standalone Mathlib statement, in a separate Lake target |
| [`Solution`](../Solution.lean) | Proved statement `BoltzmannBlowupChallenge.finite_time_focusing` |
| [`Check`](../Check.lean) | Type checks for selected declarations |
| [`CheckDecls`](../CheckDecls.lean) | The executable that resolves names cited by the blueprint |
| [`BoltzmannBlowup.AxiomAudit`](../BoltzmannBlowup/AxiomAudit.lean) | Transitive dependencies of the [audited declarations](../scripts/audited-declarations.txt) |
