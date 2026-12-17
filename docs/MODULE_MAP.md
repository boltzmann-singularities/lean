# Module map

The proof of Theorem 1 uses one solution throughout. The diagram shows mathematical dependencies, with the precise imports recorded at the top of each file. For the reverse lookup by paper claim, see [CORRESPONDENCE.md](../CORRESPONDENCE.md).

```mermaid
flowchart TD
  data["§1.2 Gaussian data"] --> moment["§2.2 Moments and conservation"]
  law["§1.1 Elastic collision law"] --> angular["§2.1 Angular averages"]
  angular --> line["(2.1) Integrated envelope"]
  data --> line
  line --> map["(2.4) Positive fixed point"]
  map --> moment
  moment --> comp["§2.3 Uniqueness"]
  angular --> comp
  map --> regular["§2.4 Smoothness"]
  moment --> phase["Critical phase continuity"]
  regular --> phase
  map --> approx["(2.5) Free approximation"]
  angular --> gain["(2.9) Small gain"]
  approx --> prof["(2.10) Moving profile"]
  gain --> blow["(1.3) Pointwise limits"]
  prof --> blow
  gain --> diff["(2.11) Endpoint differences"]
  prof --> diff
  diff --> sob["(1.4) Localised loss"]
  regular --> sob
  comp --> main["Theorem 1"]
  phase --> main
  blow --> main
  sob --> main
  main --> sol["Standalone solution"]
```

[BoltzmannSoft.lean](../BoltzmannSoft.lean) imports the library. [Challenge.lean](../Challenge.lean) is an isolated exercise. [Solution.lean](../Solution.lean) proves its statement through the library. [Check.lean](../Check.lean) and [CheckDecls.lean](../CheckDecls.lean) check the release surface and the blueprint references.

## Orientation and Theorem 1

Begin with the statement and its proof, then follow the imports for a particular clause.

- [`BoltzmannSoft.Conventions`](../BoltzmannSoft/Conventions.lean) — Soft potentials and the focusing datum
- [`BoltzmannSoft.Parameters`](../BoltzmannSoft/Parameters.lean) — Critical exponents for cutoff soft potentials
- [`BoltzmannSoft.Main`](../BoltzmannSoft/Main.lean) — The statement of Theorem 1
- [`BoltzmannSoft.MainTheorem`](../BoltzmannSoft/MainTheorem.lean) — Kinetic focusing for all cutoff soft potentials
- [`BoltzmannSoft.Examples`](../BoltzmannSoft/Examples.lean) — Certified numerical examples for Theorem 1
- [`BoltzmannSoft.ChallengeStatement.Lebesgue`](../BoltzmannSoft/ChallengeStatement/Lebesgue.lean) — Theorem 1 for angular kernels given almost everywhere
- [`BoltzmannSoft.ChallengeStatement.Main`](../BoltzmannSoft/ChallengeStatement/Main.lean) — Theorem 1 in Mathlib terms
- [`BoltzmannSoft.ChallengeStatement.Statement`](../BoltzmannSoft/ChallengeStatement/Statement.lean) — Kinetic focusing for the Boltzmann equation with cutoff soft potentials

## §1.1 · Equation (1.1) and compression

These files define the collision operator and prove the explicit comparison solution.

### Collision

- [`BoltzmannSoft.Collision.AxialLaw`](../BoltzmannSoft/Collision/AxialLaw.lean) — Uniqueness of an axially symmetric scattering law
- [`BoltzmannSoft.Collision.Geometry`](../BoltzmannSoft/Collision/Geometry.lean) — Collision geometry and the Gaussian weight
- [`BoltzmannSoft.Collision.Impact`](../BoltzmannSoft/Collision/Impact.lean) — The collision operator in impact directions
- [`BoltzmannSoft.Collision.ImpactCosine`](../BoltzmannSoft/Collision/ImpactCosine.lean) — Jacobian in the impact direction
- [`BoltzmannSoft.Collision.ImpactKernel`](../BoltzmannSoft/Collision/ImpactKernel.lean) — Angular density in the impact representation
- [`BoltzmannSoft.Collision.ImpactLaw`](../BoltzmannSoft/Collision/ImpactLaw.lean) — Impact representation of a scattering direction
- [`BoltzmannSoft.Collision.Operator`](../BoltzmannSoft/Collision/Operator.lean) — Cutoff collision operator on three-dimensional velocity space
- [`BoltzmannSoft.Collision.Symmetrisation`](../BoltzmannSoft/Collision/Symmetrisation.lean) — Even part of the angular law
- [`BoltzmannSoft.Compression.Density`](../BoltzmannSoft/Compression/Density.lean) — Density blow-up and infinite mass of the compression
- [`BoltzmannSoft.Compression.Equation`](../BoltzmannSoft/Compression/Equation.lean) — Exact cancellation for the compression solution
- [`BoltzmannSoft.Compression.Frequency`](../BoltzmannSoft/Compression/Frequency.lean) — The collision frequency for Nikol'skii's compression
- [`BoltzmannSoft.Compression.Maxwellian`](../BoltzmannSoft/Compression/Maxwellian.lean) — Nikol'skii's compression

## §1.2–1.3 · The initial datum (1.2), Remark 2 and comparisons

The Gaussian integrals, derivatives and Fourier estimates determine the critical indices.

### Data

- [`BoltzmannSoft.Data.Analytic`](../BoltzmannSoft/Data/Analytic.lean) — Analyticity of the initial density in (1.2)
- [`BoltzmannSoft.Data.Average`](../BoltzmannSoft/Data/Average.lean) — A spatial averaging inequality
- [`BoltzmannSoft.Data.Axis`](../BoltzmannSoft/Data/Axis.lean) — Fourier control by directional derivatives
- [`BoltzmannSoft.Data.Chain`](../BoltzmannSoft/Data/Chain.lean) — The phase derivative estimate of Remark 2
- [`BoltzmannSoft.Data.CriticalWeight`](../BoltzmannSoft/Data/CriticalWeight.lean) — Velocity integral for the fractional Sobolev estimate in §1.2
- [`BoltzmannSoft.Data.DerivativeNorm`](../BoltzmannSoft/Data/DerivativeNorm.lean) — Controlling a Sobolev norm by a finite number of derivatives
- [`BoltzmannSoft.Data.Directional`](../BoltzmannSoft/Data/Directional.lean) — Exact size of spatial derivatives of the initial Gaussian
- [`BoltzmannSoft.Data.Entropy`](../BoltzmannSoft/Data/Entropy.lean) — Absolute entropy in §2.2
- [`BoltzmannSoft.Data.EntropySharp`](../BoltzmannSoft/Data/EntropySharp.lean) — The Gaussian entropy estimate with its exact constant
- [`BoltzmannSoft.Data.Exclusion`](../BoltzmannSoft/Data/Exclusion.lean) — Comparison with polynomially weighted data
- [`BoltzmannSoft.Data.Focus`](../BoltzmannSoft/Data/Focus.lean) — Divergent frequency for the free solution at the focus
- [`BoltzmannSoft.Data.Fourier`](../BoltzmannSoft/Data/Fourier.lean) — Spatial Fourier estimate for the sheared datum
- [`BoltzmannSoft.Data.GagliardoNirenberg`](../BoltzmannSoft/Data/GagliardoNirenberg.lean) — Weighted Gagliardo–Nirenberg inequality
- [`BoltzmannSoft.Data.Gaussian`](../BoltzmannSoft/Data/Gaussian.lean) — Gaussian integrability
- [`BoltzmannSoft.Data.GaussianIntegrals`](../BoltzmannSoft/Data/GaussianIntegrals.lean) — Integrated Gaussian estimates for the initial datum
- [`BoltzmannSoft.Data.IntegralTest`](../BoltzmannSoft/Data/IntegralTest.lean) — Integrable borderline tails of the datum
- [`BoltzmannSoft.Data.Intrinsic`](../BoltzmannSoft/Data/Intrinsic.lean) — Intrinsic obstruction to focusing and the exact bounded derivative threshold
- [`BoltzmannSoft.Data.Moments`](../BoltzmannSoft/Data/Moments.lean) — Mass and both second moments of (1.2)
- [`BoltzmannSoft.Data.PhysicalSlice`](../BoltzmannSoft/Data/PhysicalSlice.lean) — The spatial Fourier norm before shearing
- [`BoltzmannSoft.Data.Previous`](../BoltzmannSoft/Data/Previous.lean) — Comparison with earlier regularity conditions
- [`BoltzmannSoft.Data.RadialLimits`](../BoltzmannSoft/Data/RadialLimits.lean) — Leading radial densities of the frequency and kinetic energy
- [`BoltzmannSoft.Data.RadialModel`](../BoltzmannSoft/Data/RadialModel.lean) — The two radial integral tests after the datum
- [`BoltzmannSoft.Data.SharpSobolev`](../BoltzmannSoft/Data/SharpSobolev.lean) — Sharpness of the initial Sobolev exponent
- [`BoltzmannSoft.Data.Sobolev`](../BoltzmannSoft/Data/Sobolev.lean) — Full phase-space Sobolev regularity of the initial datum
- [`BoltzmannSoft.Data.SpatialScaling`](../BoltzmannSoft/Data/SpatialScaling.lean) — Two-sided spatial Sobolev scaling at every nonnegative order
- [`BoltzmannSoft.Data.Symbol`](../BoltzmannSoft/Data/Symbol.lean) — Derivatives of the radial weights
- [`BoltzmannSoft.Data.Velocity`](../BoltzmannSoft/Data/Velocity.lean) — Velocity regularity of the sheared datum

## §2.1 · Angular law, shells and characteristic estimates

The angular and radial estimates feed both the line bound (2.1) and the treatment of the gain near the focus (2.9).

### Angular

- [`BoltzmannSoft.Angular.Average`](../BoltzmannSoft/Angular/Average.lean) — Uniform angular estimates for the two velocity shifts
- [`BoltzmannSoft.Angular.Caps`](../BoltzmannSoft/Angular/Caps.lean) — An angular average vanishing at high relative speed
- [`BoltzmannSoft.Angular.Conditional`](../BoltzmannSoft/Angular/Conditional.lean) — The normalised angular law in the shell proof
- [`BoltzmannSoft.Angular.Cosine`](../BoltzmannSoft/Angular/Cosine.lean) — Null sets of collision cosines
- [`BoltzmannSoft.Angular.Critical`](../BoltzmannSoft/Angular/Critical.lean) — Logarithmic growth of radial mass
- [`BoltzmannSoft.Angular.Cylindrical`](../BoltzmannSoft/Angular/Cylindrical.lean) — Cylindrical coordinates for the collision measure
- [`BoltzmannSoft.Angular.Direction`](../BoltzmannSoft/Angular/Direction.lean) — The exact law conditional on the cosine
- [`BoltzmannSoft.Angular.Envelope`](../BoltzmannSoft/Angular/Envelope.lean) — Reducing the envelope to the scalar integral
- [`BoltzmannSoft.Angular.Euclidean`](../BoltzmannSoft/Angular/Euclidean.lean) — Euclidean polar coordinates
- [`BoltzmannSoft.Angular.Gain`](../BoltzmannSoft/Angular/Gain.lean) — The gain has smaller order than the frequency
- [`BoltzmannSoft.Angular.Gaussian`](../BoltzmannSoft/Angular/Gaussian.lean) — The Gaussian cutoff in the borderline integral
- [`BoltzmannSoft.Angular.Geometry`](../BoltzmannSoft/Angular/Geometry.lean) — The fast and slow outgoing profiles
- [`BoltzmannSoft.Angular.Isotropy`](../BoltzmannSoft/Angular/Isotropy.lean) — Randomising the direction of an isotropic vector
- [`BoltzmannSoft.Angular.Law`](../BoltzmannSoft/Angular/Law.lean) — Uniform angular estimates for the two velocity shifts
- [`BoltzmannSoft.Angular.Layercake`](../BoltzmannSoft/Angular/Layercake.lean) — Rearrangement of three radial factors
- [`BoltzmannSoft.Angular.Log`](../BoltzmannSoft/Angular/Log.lean) — The Gaussian cutoff in the borderline integral
- [`BoltzmannSoft.Angular.LogRadial`](../BoltzmannSoft/Angular/LogRadial.lean) — Logarithmic growth of radial mass
- [`BoltzmannSoft.Angular.LogTail`](../BoltzmannSoft/Angular/LogTail.lean) — The scalar logarithmic integral
- [`BoltzmannSoft.Angular.Majorant`](../BoltzmannSoft/Angular/Majorant.lean) — Integrating out the angular majorant
- [`BoltzmannSoft.Angular.Normalisation`](../BoltzmannSoft/Angular/Normalisation.lean) — Mass of a cutoff angular distribution
- [`BoltzmannSoft.Angular.Polar`](../BoltzmannSoft/Angular/Polar.lean) — Polar decomposition in velocity space
- [`BoltzmannSoft.Angular.Projection`](../BoltzmannSoft/Angular/Projection.lean) — Distribution of the scattering cosine
- [`BoltzmannSoft.Angular.Radial`](../BoltzmannSoft/Angular/Radial.lean) — Randomising the direction of an isotropic vector
- [`BoltzmannSoft.Angular.Rearrangement`](../BoltzmannSoft/Angular/Rearrangement.lean) — A uniform logarithmic bound on loss and gain
- [`BoltzmannSoft.Angular.Rotation`](../BoltzmannSoft/Angular/Rotation.lean) — Rotating the collision axes
- [`BoltzmannSoft.Angular.Sphere`](../BoltzmannSoft/Angular/Sphere.lean) — Rotating the collision axes
- [`BoltzmannSoft.Angular.Symmetry`](../BoltzmannSoft/Angular/Symmetry.lean) — Symmetrisation and absolute integrability

### Characteristics

- [`BoltzmannSoft.Characteristics.Affine`](../BoltzmannSoft/Characteristics/Affine.lean) — The density after a shift and dilation of a uniform shell
- [`BoltzmannSoft.Characteristics.Ball`](../BoltzmannSoft/Characteristics/Ball.lean) — The ball estimate for the exact logarithmic profile
- [`BoltzmannSoft.Characteristics.BoundedAngle`](../BoltzmannSoft/Characteristics/BoundedAngle.lean) — Angular decay for an essentially bounded cutoff
- [`BoltzmannSoft.Characteristics.BoundedGain`](../BoltzmannSoft/Characteristics/BoundedGain.lean) — Uniform quadratic gain for a bounded angular density
- [`BoltzmannSoft.Characteristics.Constants`](../BoltzmannSoft/Characteristics/Constants.lean) — Uniform constants for the estimate along characteristics
- [`BoltzmannSoft.Characteristics.Displacement`](../BoltzmannSoft/Characteristics/Displacement.lean) — Uniform estimates for each outgoing velocity
- [`BoltzmannSoft.Characteristics.Envelope`](../BoltzmannSoft/Characteristics/Envelope.lean) — The estimate along characteristics
- [`BoltzmannSoft.Characteristics.Integration`](../BoltzmannSoft/Characteristics/Integration.lean) — Time integration and the relative-speed power
- [`BoltzmannSoft.Characteristics.Line`](../BoltzmannSoft/Characteristics/Line.lean) — Integration along a line
- [`BoltzmannSoft.Characteristics.Pair`](../BoltzmannSoft/Characteristics/Pair.lean) — The larger of the two outgoing brackets
- [`BoltzmannSoft.Characteristics.Radial`](../BoltzmannSoft/Characteristics/Radial.lean) — The radial integral in the characteristic bound
- [`BoltzmannSoft.Characteristics.Rays`](../BoltzmannSoft/Characteristics/Rays.lean) — Separation of radius and angular variables
- [`BoltzmannSoft.Characteristics.Scales`](../BoltzmannSoft/Characteristics/Scales.lean) — Small relative speeds and the dyadic sum
- [`BoltzmannSoft.Characteristics.Shell`](../BoltzmannSoft/Characteristics/Shell.lean) — The shell estimate for the gain and the loss
- [`BoltzmannSoft.Characteristics.ShellLaw`](../BoltzmannSoft/Characteristics/ShellLaw.lean) — Joint averaging on a shell
- [`BoltzmannSoft.Characteristics.ShellShift`](../BoltzmannSoft/Characteristics/ShellShift.lean) — Exact shell average of a translated profile
- [`BoltzmannSoft.Characteristics.Shift`](../BoltzmannSoft/Characteristics/Shift.lean) — Translated profiles in the line integral
- [`BoltzmannSoft.Characteristics.Supplements`](../BoltzmannSoft/Characteristics/Supplements.lean) — Intermediate estimates in the proof along characteristics
- [`BoltzmannSoft.Characteristics.Threshold`](../BoltzmannSoft/Characteristics/Threshold.lean) — Computing an admissible amplitude by rational arithmetic
- [`BoltzmannSoft.Characteristics.Uniform.Ball`](../BoltzmannSoft/Characteristics/Uniform/Ball.lean) — The ball estimate for the exact logarithmic profile
- [`BoltzmannSoft.Characteristics.Uniform.Pair`](../BoltzmannSoft/Characteristics/Uniform/Pair.lean) — The larger of the two outgoing brackets
- [`BoltzmannSoft.Characteristics.Uniform.Profile`](../BoltzmannSoft/Characteristics/Uniform/Profile.lean) — The common profile for the two characteristic estimates
- [`BoltzmannSoft.Characteristics.Uniform.Radial`](../BoltzmannSoft/Characteristics/Uniform/Radial.lean) — The common radial integral in positive dimension
- [`BoltzmannSoft.Characteristics.Uniform.ShellShift`](../BoltzmannSoft/Characteristics/Uniform/ShellShift.lean) — Common bound for the translated shell average
- [`BoltzmannSoft.Characteristics.Uniform.Shift`](../BoltzmannSoft/Characteristics/Uniform/Shift.lean) — Translated profiles in positive dimension at most three
- [`BoltzmannSoft.Characteristics.Uniform.Time`](../BoltzmannSoft/Characteristics/Uniform/Time.lean) — Time integration on a characteristic
- [`BoltzmannSoft.Characteristics.Velocity`](../BoltzmannSoft/Characteristics/Velocity.lean) — Velocity integrals after the time estimate

## §2.2 · Existence and conservation

The same Picard limit enters the conservation, comparison, regularity and singularity proofs. The large-time obstruction of Remark 3 uses the lower bound along free lines.

### Mild

- [`BoltzmannSoft.Mild.Attenuation`](../BoltzmannSoft/Mild/Attenuation.lean) — Damping and signed frequency estimates
- [`BoltzmannSoft.Mild.Bounds`](../BoltzmannSoft/Mild/Bounds.lean) — Integrability along each characteristic
- [`BoltzmannSoft.Mild.Characteristic`](../BoltzmannSoft/Mild/Characteristic.lean) — The constructed representative is mild on every characteristic
- [`BoltzmannSoft.Mild.Classical`](../BoltzmannSoft/Mild/Classical.lean) — Classical Boltzmann equation up to the initial time
- [`BoltzmannSoft.Mild.Collision`](../BoltzmannSoft/Mild/Collision.lean) — Continuity of collisions away from the exceptional time
- [`BoltzmannSoft.Mild.Continuity`](../BoltzmannSoft/Mild/Continuity.lean) — Joint continuity and the characteristic derivative
- [`BoltzmannSoft.Mild.Equation`](../BoltzmannSoft/Mild/Equation.lean) — The integrated equation on every line
- [`BoltzmannSoft.Mild.Gain`](../BoltzmannSoft/Mild/Gain.lean) — Weighted gain along characteristics
- [`BoltzmannSoft.Mild.General`](../BoltzmannSoft/Mild/General.lean) — The solution operator on the data in the envelope
- [`BoltzmannSoft.Mild.Map`](../BoltzmannSoft/Mild/Map.lean) — Positive mild iteration on the continuation interval
- [`BoltzmannSoft.Mild.Measurable`](../BoltzmannSoft/Mild/Measurable.lean) — Measurability and order on the Borel ball
- [`BoltzmannSoft.Mild.Norm`](../BoltzmannSoft/Mild/Norm.lean) — The weighted supremum estimates for the positive iteration
- [`BoltzmannSoft.Mild.Profiles`](../BoltzmannSoft/Mild/Profiles.lean) — A common majorant for gain and loss
- [`BoltzmannSoft.Mild.Radial`](../BoltzmannSoft/Mild/Radial.lean) — Singular relative speed and the partner Gaussian
- [`BoltzmannSoft.Mild.Scalar`](../BoltzmannSoft/Mild/Scalar.lean) — From a damped integral to the characteristic equation
- [`BoltzmannSoft.Mild.SmallData`](../BoltzmannSoft/Mild/SmallData.lean) — Explicit small-data condition in Theorem 1
- [`BoltzmannSoft.Mild.Time`](../BoltzmannSoft/Mild/Time.lean) — Time domination and continuity through the focus
- [`BoltzmannSoft.Mild.WeightedIteration`](../BoltzmannSoft/Mild/WeightedIteration.lean) — The pointwise weighted iteration for (2.4)

### Conservation

- [`BoltzmannSoft.Conservation.AttenuatedLower`](../BoltzmannSoft/Conservation/AttenuatedLower.lean) — Lower bound from finite attenuation
- [`BoltzmannSoft.Conservation.Balance`](../BoltzmannSoft/Conservation/Balance.lean) — The weighted collision identity of §§2.2–2.3
- [`BoltzmannSoft.Conservation.Bounds`](../BoltzmannSoft/Conservation/Bounds.lean) — Control on full characteristics
- [`BoltzmannSoft.Conservation.Continuation`](../BoltzmannSoft/Conservation/Continuation.lean) — Conservation, second moments and entropy of the solution
- [`BoltzmannSoft.Conservation.Exchange`](../BoltzmannSoft/Conservation/Exchange.lean) — Centre of mass and relative velocity in §2.2
- [`BoltzmannSoft.Conservation.ExtendedObstruction`](../BoltzmannSoft/Conservation/ExtendedObstruction.lean) — Large times with both collision terms interpreted as extended integrals
- [`BoltzmannSoft.Conservation.Interval`](../BoltzmannSoft/Conservation/Interval.lean) — The interval of continuation
- [`BoltzmannSoft.Conservation.Invariant`](../BoltzmannSoft/Conservation/Invariant.lean) — Symmetrising the collision integral in §2.2
- [`BoltzmannSoft.Conservation.Iteration`](../BoltzmannSoft/Conservation/Iteration.lean) — Uniform second moments of the Picard iterates
- [`BoltzmannSoft.Conservation.Law`](../BoltzmannSoft/Conservation/Law.lean) — Integration of the weighted equation in §2.2
- [`BoltzmannSoft.Conservation.Limit`](../BoltzmannSoft/Conservation/Limit.lean) — The gain moment at the fixed point
- [`BoltzmannSoft.Conservation.Line`](../BoltzmannSoft/Conservation/Line.lean) — Moving the moment integral to free lines
- [`BoltzmannSoft.Conservation.LineThreshold`](../BoltzmannSoft/Conservation/LineThreshold.lean) — Sharp threshold for the infinite-time line estimate
- [`BoltzmannSoft.Conservation.LongTime`](../BoltzmannSoft/Conservation/LongTime.lean) — Global mild solutions with bounded integrated frequency
- [`BoltzmannSoft.Conservation.Obstruction`](../BoltzmannSoft/Conservation/Obstruction.lean) — The large-times obstruction
- [`BoltzmannSoft.Conservation.Polar`](../BoltzmannSoft/Conservation/Polar.lean) — Exchange of incoming and outgoing directions
- [`BoltzmannSoft.Conservation.Source`](../BoltzmannSoft/Conservation/Source.lean) — Equality of the accumulated source moments
- [`BoltzmannSoft.Conservation.Spacetime`](../BoltzmannSoft/Conservation/Spacetime.lean) — Absolute integrability of the collision terms on spacetime
- [`BoltzmannSoft.Conservation.Supremum`](../BoltzmannSoft/Conservation/Supremum.lean) — The maximal moment on free characteristics
- [`BoltzmannSoft.Conservation.Transport`](../BoltzmannSoft/Conservation/Transport.lean) — Transport and the conserved quantities of Theorem 1
- [`BoltzmannSoft.Conservation.Vector`](../BoltzmannSoft/Conservation/Vector.lean) — Conservation of vector momentum
- [`BoltzmannSoft.Conservation.Velocity`](../BoltzmannSoft/Conservation/Velocity.lean) — Conservation of mass, momentum and kinetic energy
- [`BoltzmannSoft.Conservation.Weighted`](../BoltzmannSoft/Conservation/Weighted.lean) — The velocity weight in the conservation law

## §2.3 · Uniqueness

This branch treats competitors outside the construction ball, including the extended nonnegative interpretation.

- [`BoltzmannSoft.Comparison.Balance`](../BoltzmannSoft/Comparison/Balance.lean) — Cancellation in the comparison through the focus
- [`BoltzmannSoft.Comparison.Calculus`](../BoltzmannSoft/Comparison/Calculus.lean) — The comparison argument on a characteristic
- [`BoltzmannSoft.Comparison.Comparison`](../BoltzmannSoft/Comparison/Comparison.lean) — The comparison principle with a time-dependent frequency bound
- [`BoltzmannSoft.Comparison.Data`](../BoltzmannSoft/Comparison/Data.lean) — Conservative mild solutions of (1.1)
- [`BoltzmannSoft.Comparison.Extended`](../BoltzmannSoft/Comparison/Extended.lean) — Uniqueness for the extended nonnegative collision integrals
- [`BoltzmannSoft.Comparison.ExtendedData`](../BoltzmannSoft/Comparison/ExtendedData.lean) — Nonnegative mild equation with extended collision integrals
- [`BoltzmannSoft.Comparison.ExtendedEquivalence`](../BoltzmannSoft/Comparison/ExtendedEquivalence.lean) — Equivalence of the two nonnegative mild formulations
- [`BoltzmannSoft.Comparison.FrequencyMass`](../BoltzmannSoft/Comparison/FrequencyMass.lean) — The loss frequency is finite almost everywhere under finite mass
- [`BoltzmannSoft.Comparison.FrequencyNorm`](../BoltzmannSoft/Comparison/FrequencyNorm.lean) — The time integral of the essential supremum of the frequency
- [`BoltzmannSoft.Comparison.Integral`](../BoltzmannSoft/Comparison/Integral.lean) — The mass comparison inequality in §2.3
- [`BoltzmannSoft.Comparison.Pointwise`](../BoltzmannSoft/Comparison/Pointwise.lean) — Comparing the two gases on a line
- [`BoltzmannSoft.Comparison.Representative`](../BoltzmannSoft/Comparison/Representative.lean) — Moving the comparison to Borel representatives
- [`BoltzmannSoft.Comparison.RepresentativeCollision`](../BoltzmannSoft/Comparison/RepresentativeCollision.lean) — Collision integrals are unchanged by exceptional free lines
- [`BoltzmannSoft.Comparison.RepresentativeLines`](../BoltzmannSoft/Comparison/RepresentativeLines.lean) — A single measurable version on almost all characteristics
- [`BoltzmannSoft.Comparison.Unique`](../BoltzmannSoft/Comparison/Unique.lean) — Uniqueness among mass-preserving mild solutions
- [`BoltzmannSoft.Comparison.VelocityInputs`](../BoltzmannSoft/Comparison/VelocityInputs.lean) — Velocity integrals of competitors with finite mass
- [`BoltzmannSoft.Comparison.Weight`](../BoltzmannSoft/Comparison/Weight.lean) — The mixed loss estimate for mass-preserving competitors

## §2.4 · Smoothness

A moving-coordinate proof establishes smoothness. The signed iteration gives the estimates on the approximating sequence.

### Regularity

- [`BoltzmannSoft.Regularity.Bilinear`](../BoltzmannSoft/Regularity/Bilinear.lean) — Collision terms in relative coordinates
- [`BoltzmannSoft.Regularity.Cascade`](../BoltzmannSoft/Regularity/Cascade.lean) — The family generated by the phase derivatives
- [`BoltzmannSoft.Regularity.Collision`](../BoltzmannSoft/Regularity/Collision.lean) — Commuting mixed differences with the collision operator
- [`BoltzmannSoft.Regularity.Convolution`](../BoltzmannSoft/Regularity/Convolution.lean) — The scaled partner integral in the product estimate
- [`BoltzmannSoft.Regularity.Data`](../BoltzmannSoft/Regularity/Data.lean) — Mixed phase differences of the datum
- [`BoltzmannSoft.Regularity.Difference`](../BoltzmannSoft/Regularity/Difference.lean) — Mixed finite differences and products
- [`BoltzmannSoft.Regularity.Equation`](../BoltzmannSoft/Regularity/Equation.lean) — The integrated equation on a pre-focus slab
- [`BoltzmannSoft.Regularity.Estimate`](../BoltzmannSoft/Regularity/Estimate.lean) — Uniform phase estimates for the solution
- [`BoltzmannSoft.Regularity.ExactProduct`](../BoltzmannSoft/Regularity/ExactProduct.lean) — Product estimate in physical coordinates
- [`BoltzmannSoft.Regularity.Fixed`](../BoltzmannSoft/Regularity/Fixed.lean) — Smoothness in the original phase coordinates
- [`BoltzmannSoft.Regularity.Geometry`](../BoltzmannSoft/Regularity/Geometry.lean) — Geometry of the two terms in the collision operator
- [`BoltzmannSoft.Regularity.Growth`](../BoltzmannSoft/Regularity/Growth.lean) — Gaussian bounds on arbitrary joint derivatives
- [`BoltzmannSoft.Regularity.Joint`](../BoltzmannSoft/Regularity/Joint.lean) — Uniform mixed time and phase derivative bounds
- [`BoltzmannSoft.Regularity.Lifting`](../BoltzmannSoft/Regularity/Lifting.lean) — Lifting differentiation under the collision integral
- [`BoltzmannSoft.Regularity.Partial`](../BoltzmannSoft/Regularity/Partial.lean) — Joint smoothness on the closed pre-focus slab
- [`BoltzmannSoft.Regularity.PartialPhase`](../BoltzmannSoft/Regularity/PartialPhase.lean) — Continuous phase derivatives along lines
- [`BoltzmannSoft.Regularity.Partner`](../BoltzmannSoft/Regularity/Partner.lean) — The singular kernel and the partner Gaussian
- [`BoltzmannSoft.Regularity.PhaseDerivative`](../BoltzmannSoft/Regularity/PhaseDerivative.lean) — The phase derivative from second differences
- [`BoltzmannSoft.Regularity.PhaseDyadic`](../BoltzmannSoft/Regularity/PhaseDyadic.lean) — Differentiating by dyadic increments
- [`BoltzmannSoft.Regularity.PhaseFrechet`](../BoltzmannSoft/Regularity/PhaseFrechet.lean) — Continuity of phase derivatives in operator norm
- [`BoltzmannSoft.Regularity.PhaseSmooth`](../BoltzmannSoft/Regularity/PhaseSmooth.lean) — Smooth phase dependence from mixed increments
- [`BoltzmannSoft.Regularity.Physical`](../BoltzmannSoft/Regularity/Physical.lean) — Phase derivative bounds in physical coordinates
- [`BoltzmannSoft.Regularity.Product`](../BoltzmannSoft/Regularity/Product.lean) — Product bound for the weighted increments
- [`BoltzmannSoft.Regularity.Smooth`](../BoltzmannSoft/Regularity/Smooth.lean) — Joint smoothness on a pre-focus slab
- [`BoltzmannSoft.Regularity.Solution`](../BoltzmannSoft/Regularity/Solution.lean) — Regularity of the positive fixed point
- [`BoltzmannSoft.Regularity.Tame`](../BoltzmannSoft/Regularity/Tame.lean) — Growth classes for differentiating the equation
- [`BoltzmannSoft.Regularity.TameCollision`](../BoltzmannSoft/Regularity/TameCollision.lean) — Polynomially weighted collision integrals
- [`BoltzmannSoft.Regularity.TimeCollision`](../BoltzmannSoft/Regularity/TimeCollision.lean) — Time differentiation of a nested collision
- [`BoltzmannSoft.Regularity.TimeFTC`](../BoltzmannSoft/Regularity/TimeFTC.lean) — Time integration of the differentiated characteristic equation
- [`BoltzmannSoft.Regularity.TimeShift`](../BoltzmannSoft/Regularity/TimeShift.lean) — Time differentiation at displaced phase points
- [`BoltzmannSoft.Regularity.Trace`](../BoltzmannSoft/Regularity/Trace.lean) — Time and phase derivatives in physical coordinates
- [`BoltzmannSoft.Regularity.Volterra`](../BoltzmannSoft/Regularity/Volterra.lean) — Closing a regularised derivative bound
- [`BoltzmannSoft.Regularity.Weights`](../BoltzmannSoft/Regularity/Weights.lean) — Moving coordinates and logarithmic weights

### Signed

- [`BoltzmannSoft.Signed.Bounds`](../BoltzmannSoft/Signed/Bounds.lean) — Estimates for all signed iterates
- [`BoltzmannSoft.Signed.Coordinate`](../BoltzmannSoft/Signed/Coordinate.lean) — Coordinate derivatives in phase space
- [`BoltzmannSoft.Signed.Equation`](../BoltzmannSoft/Signed/Equation.lean) — The differentiated signed iteration
- [`BoltzmannSoft.Signed.Iteration`](../BoltzmannSoft/Signed/Iteration.lean) — The signed Picard iteration before focusing
- [`BoltzmannSoft.Signed.Leibniz`](../BoltzmannSoft/Signed/Leibniz.lean) — Differentiating the relative-velocity integral
- [`BoltzmannSoft.Signed.Limit`](../BoltzmannSoft/Signed/Limit.lean) — Uniform convergence of the mixed phase derivatives
- [`BoltzmannSoft.Signed.Maximum`](../BoltzmannSoft/Signed/Maximum.lean) — Weighted supremum of mixed phase derivatives
- [`BoltzmannSoft.Signed.Moving`](../BoltzmannSoft/Signed/Moving.lean) — The signed recursion in characteristic coordinates
- [`BoltzmannSoft.Signed.Physical`](../BoltzmannSoft/Signed/Physical.lean) — Local convergence in the original phase coordinates
- [`BoltzmannSoft.Signed.Product`](../BoltzmannSoft/Signed/Product.lean) — The differentiated product with a common constant for all angular densities
- [`BoltzmannSoft.Signed.Recurrence`](../BoltzmannSoft/Signed/Recurrence.lean) — The recurrence for the signed phase derivatives
- [`BoltzmannSoft.Signed.Regularity`](../BoltzmannSoft/Signed/Regularity.lean) — Phase derivatives of the signed iterates
- [`BoltzmannSoft.Signed.TopOrder`](../BoltzmannSoft/Signed/TopOrder.lean) — Comparing physical partial derivatives with derivatives along characteristics

## §2.4 · Critical Sobolev continuity

The Fourier estimates apply to slices and their differences. Transport carries continuity to physical coordinates.

- [`BoltzmannSoft.Phase.Adjacent`](../BoltzmannSoft/Phase/Adjacent.lean) — Interpolation of the integer estimates at the shell frequency
- [`BoltzmannSoft.Phase.Before`](../BoltzmannSoft/Phase/Before.lean) — The fixed point is continuous at the critical phase Sobolev exponent
- [`BoltzmannSoft.Phase.Continuity`](../BoltzmannSoft/Phase/Continuity.lean) — Sobolev regularity along the characteristics
- [`BoltzmannSoft.Phase.DifferenceMultiplier`](../BoltzmannSoft/Phase/DifferenceMultiplier.lean) — Fourier multipliers of repeated forward differences
- [`BoltzmannSoft.Phase.Dyadic`](../BoltzmannSoft/Phase/Dyadic.lean) — A dyadic Fourier bound from directional differences
- [`BoltzmannSoft.Phase.Estimate`](../BoltzmannSoft/Phase/Estimate.lean) — The critical weighted estimate for a phase slice
- [`BoltzmannSoft.Phase.Euclidean`](../BoltzmannSoft/Phase/Euclidean.lean) — Phase Fourier integrals on Euclidean six-space
- [`BoltzmannSoft.Phase.Fatou`](../BoltzmannSoft/Phase/Fatou.lean) — Passing to the limit in phase Fourier estimates
- [`BoltzmannSoft.Phase.Fourier`](../BoltzmannSoft/Phase/Fourier.lean) — Fourier transforms on phase space
- [`BoltzmannSoft.Phase.Helmholtz`](../BoltzmannSoft/Phase/Helmholtz.lean) — The differential operator for the integer Sobolev estimate
- [`BoltzmannSoft.Phase.Integer`](../BoltzmannSoft/Phase/Integer.lean) — Integration by parts in integer Sobolev spaces
- [`BoltzmannSoft.Phase.Interpretation`](../BoltzmannSoft/Phase/Interpretation.lean) — The Hilbert-space meaning of phase Sobolev continuity
- [`BoltzmannSoft.Phase.Linearity`](../BoltzmannSoft/Phase/Linearity.lean) — Fourier linearity on the integrable phase Sobolev class
- [`BoltzmannSoft.Phase.Overlap`](../BoltzmannSoft/Phase/Overlap.lean) — Bounded overlap for a finite sum in H^s
- [`BoltzmannSoft.Phase.Pairing`](../BoltzmannSoft/Phase/Pairing.lean) — Integration by parts for finite differences in phase space
- [`BoltzmannSoft.Phase.Partition`](../BoltzmannSoft/Phase/Partition.lean) — Smooth dyadic partition in velocity
- [`BoltzmannSoft.Phase.Plancherel`](../BoltzmannSoft/Phase/Plancherel.lean) — Plancherel for classical Fourier integrals
- [`BoltzmannSoft.Phase.Reverse`](../BoltzmannSoft/Phase/Reverse.lean) — The reverse inequality for the dyadic difference formula
- [`BoltzmannSoft.Phase.Shear`](../BoltzmannSoft/Phase/Shear.lean) — Returning from y = x + v to the original coordinates
- [`BoltzmannSoft.Phase.ShellContinuity`](../BoltzmannSoft/Phase/ShellContinuity.lean) — Continuity of one dyadic velocity piece
- [`BoltzmannSoft.Phase.ShellDerivative`](../BoltzmannSoft/Phase/ShellDerivative.lean) — Derivative estimates on each velocity shell
- [`BoltzmannSoft.Phase.ShellGaussian`](../BoltzmannSoft/Phase/ShellGaussian.lean) — Gaussian domination on a bounded velocity shell
- [`BoltzmannSoft.Phase.ShellMass`](../BoltzmannSoft/Phase/ShellMass.lean) — Summable mass on velocity shells
- [`BoltzmannSoft.Phase.ShellSeries`](../BoltzmannSoft/Phase/ShellSeries.lean) — Arbitrary finite sums of velocity pieces
- [`BoltzmannSoft.Phase.ShellSobolev`](../BoltzmannSoft/Phase/ShellSobolev.lean) — The critical sum of squared norms of the velocity pieces
- [`BoltzmannSoft.Phase.ShellTail`](../BoltzmannSoft/Phase/ShellTail.lean) — Uniform estimates for the infinite tails
- [`BoltzmannSoft.Phase.Strong`](../BoltzmannSoft/Phase/Strong.lean) — Strong continuity of free transport at every real Sobolev order
- [`BoltzmannSoft.Phase.Summation`](../BoltzmannSoft/Phase/Summation.lean) — The critical gain in the dyadic difference sum
- [`BoltzmannSoft.Phase.Time`](../BoltzmannSoft/Phase/Time.lean) — Strong continuity of the free shear in Theorem 1
- [`BoltzmannSoft.Phase.TimeGap`](../BoltzmannSoft/Phase/TimeGap.lean) — Squared Fourier differences under small shears
- [`BoltzmannSoft.Phase.TimeTransport`](../BoltzmannSoft/Phase/TimeTransport.lean) — Time-dependent transport in phase Sobolev spaces
- [`BoltzmannSoft.Phase.TransportBound`](../BoltzmannSoft/Phase/TransportBound.lean) — Free transport on the Fourier side at all real Sobolev orders
- [`BoltzmannSoft.Phase.UniformDerivative`](../BoltzmannSoft/Phase/UniformDerivative.lean) — Uniformity of the derivative constants over the angular laws
- [`BoltzmannSoft.Phase.UniformSobolev`](../BoltzmannSoft/Phase/UniformSobolev.lean) — Uniformity of the Sobolev constants
- [`BoltzmannSoft.Phase.VelocityConvergence`](../BoltzmannSoft/Phase/VelocityConvergence.lean) — Uniform convergence in the critical Sobolev norm
- [`BoltzmannSoft.Phase.Weighted`](../BoltzmannSoft/Phase/Weighted.lean) — Critical phase Sobolev continuity from a weighted mass estimate

## §2.5 · Frequency profile and pointwise singularity

Logarithmic rescaling separates the central and displaced rays. The final one-dimensional observation in Remark 4 is also listed here.

### Profile

- [`BoltzmannSoft.Profile.AnnularPolar`](../BoltzmannSoft/Profile/AnnularPolar.lean) — The logarithmic annulus in the proof of the frequency profile
- [`BoltzmannSoft.Profile.Annulus`](../BoltzmannSoft/Profile/Annulus.lean) — Reduction of the frequency to the paper's annulus
- [`BoltzmannSoft.Profile.Cutoff`](../BoltzmannSoft/Profile/Cutoff.lean) — Rescaled radial integral in `eq:profile` (2.10)
- [`BoltzmannSoft.Profile.Dominated`](../BoltzmannSoft/Profile/Dominated.lean) — Integrating the normalised profile
- [`BoltzmannSoft.Profile.Domination`](../BoltzmannSoft/Profile/Domination.lean) — Dominated convergence on velocity rays
- [`BoltzmannSoft.Profile.Frequency`](../BoltzmannSoft/Profile/Frequency.lean) — Uniform frequency on the moving slabs
- [`BoltzmannSoft.Profile.GaussianCutoff`](../BoltzmannSoft/Profile/GaussianCutoff.lean) — Pointwise Gaussian cutoff in (2.10)
- [`BoltzmannSoft.Profile.Geometry`](../BoltzmannSoft/Profile/Geometry.lean) — Moving samples and the Gaussian majorant
- [`BoltzmannSoft.Profile.MovingGeometry`](../BoltzmannSoft/Profile/MovingGeometry.lean) — Pointwise Gaussian thresholds for moving slabs
- [`BoltzmannSoft.Profile.MovingIntegrals`](../BoltzmannSoft/Profile/MovingIntegrals.lean) — Integrating the moving profile in arbitrary finite dimension
- [`BoltzmannSoft.Profile.MovingRay`](../BoltzmannSoft/Profile/MovingRay.lean) — The full rescaled integrand in dimensions two and three
- [`BoltzmannSoft.Profile.OriginLimits`](../BoltzmannSoft/Profile/OriginLimits.lean) — Scalar limits along the zero characteristic
- [`BoltzmannSoft.Profile.Polar`](../BoltzmannSoft/Profile/Polar.lean) — Logarithmic polar coordinates for the full frequency
- [`BoltzmannSoft.Profile.PolarChange`](../BoltzmannSoft/Profile/PolarChange.lean) — Logarithmic polar coordinates in arbitrary finite dimension
- [`BoltzmannSoft.Profile.PowerBounds`](../BoltzmannSoft/Profile/PowerBounds.lean) — Integrable errors for the velocity replacements
- [`BoltzmannSoft.Profile.Radial`](../BoltzmannSoft/Profile/Radial.lean) — The radial density of the rescaled frequency
- [`BoltzmannSoft.Profile.Replacement`](../BoltzmannSoft/Profile/Replacement.lean) — Replacing the nonlinear density and relative speed
- [`BoltzmannSoft.Profile.Rescaling`](../BoltzmannSoft/Profile/Rescaling.lean) — Scalar rescaling for the velocity integral
- [`BoltzmannSoft.Profile.Samples`](../BoltzmannSoft/Profile/Samples.lean) — Pointwise limit of the rescaled nonlinear solution
- [`BoltzmannSoft.Profile.Scale`](../BoltzmannSoft/Profile/Scale.lean) — Logarithmic scale and stencil coefficients
- [`BoltzmannSoft.Profile.Solution`](../BoltzmannSoft/Profile/Solution.lean) — The nonlinear solution on moving slabs
- [`BoltzmannSoft.Singularity.CapMass`](../BoltzmannSoft/Singularity/CapMass.lean) — Angular mass of the two shrinking caps
- [`BoltzmannSoft.Singularity.Density`](../BoltzmannSoft/Singularity/Density.lean) — Divergence of the density at the focus
- [`BoltzmannSoft.Singularity.LeftSlope`](../BoltzmannSoft/Singularity/LeftSlope.lean) — Left difference quotients at the focusing time
- [`BoltzmannSoft.Singularity.OneDimensional`](../BoltzmannSoft/Singularity/OneDimensional.lean) — One-dimensional elastic collisions
- [`BoltzmannSoft.Singularity.Origin`](../BoltzmannSoft/Singularity/Origin.lean) — The time trace at the origin
- [`BoltzmannSoft.Singularity.Solution`](../BoltzmannSoft/Singularity/Solution.lean) — The pointwise singularity of the mild fixed point

## §2.6 · Finite differences and local mixed norms

The quantitative endpoint inequality gives the derivative obstruction and the localised Sobolev limsup.

### Spatial

- [`BoltzmannSoft.Spatial.Application`](../BoltzmannSoft/Spatial/Application.lean) — From the frequency profile to the spatial obstruction
- [`BoltzmannSoft.Spatial.Difference`](../BoltzmannSoft/Spatial/Difference.lean) — Second and third spatial differences along characteristics
- [`BoltzmannSoft.Spatial.Forward`](../BoltzmannSoft/Spatial/Forward.lean) — Forward difference at the two characteristic endpoints
- [`BoltzmannSoft.Spatial.LogDifference`](../BoltzmannSoft/Spatial/LogDifference.lean) — The full logarithmic estimate for spatial differences
- [`BoltzmannSoft.Spatial.MVT`](../BoltzmannSoft/Spatial/MVT.lean) — Mean value formula and spatial unboundedness
- [`BoltzmannSoft.Spatial.Quantitative`](../BoltzmannSoft/Spatial/Quantitative.lean) — Sign and size of the spatial difference
- [`BoltzmannSoft.Spatial.Solution`](../BoltzmannSoft/Spatial/Solution.lean) — Spatial singularity of the soft-potential solution
- [`BoltzmannSoft.Spatial.Stencil`](../BoltzmannSoft/Spatial/Stencil.lean) — Uniform estimates at bounded observation velocities
- [`BoltzmannSoft.Spatial.Theorem`](../BoltzmannSoft/Spatial/Theorem.lean) — First-axis traces and the two stencils

### Sobolev

- [`BoltzmannSoft.Sobolev.Blowup`](../BoltzmannSoft/Sobolev/Blowup.lean) — Localised Sobolev blowup for real cutoffs
- [`BoltzmannSoft.Sobolev.Compact`](../BoltzmannSoft/Sobolev/Compact.lean) — Finiteness of all local mixed norms in Theorem 1 (`eq:sob`, (1.4))
- [`BoltzmannSoft.Sobolev.Complex`](../BoltzmannSoft/Sobolev/Complex.lean) — Localised Sobolev blowup for complex cutoffs
- [`BoltzmannSoft.Sobolev.ComplexNorm`](../BoltzmannSoft/Sobolev/ComplexNorm.lean) — Real parts in the complex mixed Sobolev norm
- [`BoltzmannSoft.Sobolev.ComplexQuantitative`](../BoltzmannSoft/Sobolev/ComplexQuantitative.lean) — The quantitative mixed Sobolev estimate for complex cutoffs
- [`BoltzmannSoft.Sobolev.Fourier`](../BoltzmannSoft/Sobolev/Fourier.lean) — Spatial finite differences by Fourier inversion
- [`BoltzmannSoft.Sobolev.Limits`](../BoltzmannSoft/Sobolev/Limits.lean) — The infinite upper limit in Theorem 1
- [`BoltzmannSoft.Sobolev.Multiplier`](../BoltzmannSoft/Sobolev/Multiplier.lean) — The multiplier bound in Theorem 1, `eq:sob` (1.4)
- [`BoltzmannSoft.Sobolev.Norm`](../BoltzmannSoft/Sobolev/Norm.lean) — The mixed norm in Theorem 1, `eq:sob` (1.4)
- [`BoltzmannSoft.Sobolev.Quantitative`](../BoltzmannSoft/Sobolev/Quantitative.lean) — Quantitative mixed Sobolev loss
- [`BoltzmannSoft.Sobolev.Stencil`](../BoltzmannSoft/Sobolev/Stencil.lean) — Localisation of the parallel stencils in Theorem 1
- [`BoltzmannSoft.Sobolev.Weight`](../BoltzmannSoft/Sobolev/Weight.lean) — Cauchy–Schwarz for the spatial estimate in Theorem 1

## Remark 4 · Two dimensions

The planar proof has its own angular law, powers and time threshold. It reuses dimension-independent estimates where possible.

### Plane · Statements and parameters

- [`BoltzmannSoft.Plane.Conventions`](../BoltzmannSoft/Plane/Conventions.lean) — The dimension-two remark, soft potentials and the focusing datum
- [`BoltzmannSoft.Plane.Interval`](../BoltzmannSoft/Plane/Interval.lean) — The planar interval of continuation
- [`BoltzmannSoft.Plane.Main`](../BoltzmannSoft/Plane/Main.lean) — Remark 4, kinetic focusing in dimension two
- [`BoltzmannSoft.Plane.Raw`](../BoltzmannSoft/Plane/Raw.lean) — Remark 4 for the supplied planar scattering density

### Plane · Angular

- [`BoltzmannSoft.Plane.Angular.Arcs`](../BoltzmannSoft/Plane/Angular/Arcs.lean) — The two exceptional directions have zero circular measure
- [`BoltzmannSoft.Plane.Angular.Average`](../BoltzmannSoft/Plane/Angular/Average.lean) — Uniform angular estimates for the two velocity shifts
- [`BoltzmannSoft.Plane.Angular.Caps`](../BoltzmannSoft/Plane/Angular/Caps.lean) — An angular average vanishing at high relative speed
- [`BoltzmannSoft.Plane.Angular.Gain`](../BoltzmannSoft/Plane/Angular/Gain.lean) — The gain has smaller order than the frequency
- [`BoltzmannSoft.Plane.Angular.Geometry`](../BoltzmannSoft/Plane/Angular/Geometry.lean) — The fast and slow outgoing profiles
- [`BoltzmannSoft.Plane.Angular.Lebesgue`](../BoltzmannSoft/Plane/Angular/Lebesgue.lean) — The original angular law in dimension two
- [`BoltzmannSoft.Plane.Angular.Log`](../BoltzmannSoft/Plane/Angular/Log.lean) — The Gaussian cutoff in the borderline integral
- [`BoltzmannSoft.Plane.Angular.LogRadial`](../BoltzmannSoft/Plane/Angular/LogRadial.lean) — Logarithmic growth of radial mass
- [`BoltzmannSoft.Plane.Angular.Majorant`](../BoltzmannSoft/Plane/Angular/Majorant.lean) — Integrating out the angular majorant
- [`BoltzmannSoft.Plane.Angular.Normalisation`](../BoltzmannSoft/Plane/Angular/Normalisation.lean) — Mass of a cutoff angular distribution
- [`BoltzmannSoft.Plane.Angular.Polar`](../BoltzmannSoft/Plane/Angular/Polar.lean) — Polar decomposition in velocity space
- [`BoltzmannSoft.Plane.Angular.Radial`](../BoltzmannSoft/Plane/Angular/Radial.lean) — Randomising the direction of an isotropic vector
- [`BoltzmannSoft.Plane.Angular.Rearrangement`](../BoltzmannSoft/Plane/Angular/Rearrangement.lean) — A uniform logarithmic bound on loss and gain
- [`BoltzmannSoft.Plane.Angular.Representative`](../BoltzmannSoft/Plane/Angular/Representative.lean) — A Borel density from one circular normalisation
- [`BoltzmannSoft.Plane.Angular.Rotation`](../BoltzmannSoft/Plane/Angular/Rotation.lean) — Rotating the collision axes

### Plane · Characteristics

- [`BoltzmannSoft.Plane.Characteristics.Ball`](../BoltzmannSoft/Plane/Characteristics/Ball.lean) — Ball averages of the planar profile
- [`BoltzmannSoft.Plane.Characteristics.Constants`](../BoltzmannSoft/Plane/Characteristics/Constants.lean) — Constants in the planar characteristic estimate
- [`BoltzmannSoft.Plane.Characteristics.Displacement`](../BoltzmannSoft/Plane/Characteristics/Displacement.lean) — Averaging planar outgoing velocities
- [`BoltzmannSoft.Plane.Characteristics.Envelope`](../BoltzmannSoft/Plane/Characteristics/Envelope.lean) — The characteristic estimate in the plane
- [`BoltzmannSoft.Plane.Characteristics.Integration`](../BoltzmannSoft/Plane/Characteristics/Integration.lean) — Time integration for planar relative velocities
- [`BoltzmannSoft.Plane.Characteristics.Line`](../BoltzmannSoft/Plane/Characteristics/Line.lean) — The planar Gaussian along a line
- [`BoltzmannSoft.Plane.Characteristics.Pair`](../BoltzmannSoft/Plane/Characteristics/Pair.lean) — Comparison of the planar outgoing brackets
- [`BoltzmannSoft.Plane.Characteristics.Radial`](../BoltzmannSoft/Plane/Characteristics/Radial.lean) — The planar radial integral
- [`BoltzmannSoft.Plane.Characteristics.Rays`](../BoltzmannSoft/Plane/Characteristics/Rays.lean) — Radial and angular variables in the plane
- [`BoltzmannSoft.Plane.Characteristics.Shell`](../BoltzmannSoft/Plane/Characteristics/Shell.lean) — Gain and loss averages on a planar annulus
- [`BoltzmannSoft.Plane.Characteristics.ShellLaw`](../BoltzmannSoft/Plane/Characteristics/ShellLaw.lean) — The joint law on a planar annulus
- [`BoltzmannSoft.Plane.Characteristics.ShellShift`](../BoltzmannSoft/Plane/Characteristics/ShellShift.lean) — Translated profile averages on planar annuli
- [`BoltzmannSoft.Plane.Characteristics.Shift`](../BoltzmannSoft/Plane/Characteristics/Shift.lean) — Translated planar profiles in the characteristic integral
- [`BoltzmannSoft.Plane.Characteristics.Supplements`](../BoltzmannSoft/Plane/Characteristics/Supplements.lean) — Intermediate estimates along planar characteristics
- [`BoltzmannSoft.Plane.Characteristics.Velocity`](../BoltzmannSoft/Plane/Characteristics/Velocity.lean) — Planar velocity integrals after time integration

### Plane · Collision

- [`BoltzmannSoft.Plane.Collision.Geometry`](../BoltzmannSoft/Plane/Collision/Geometry.lean) — Collision geometry and the Gaussian weight
- [`BoltzmannSoft.Plane.Collision.Operator`](../BoltzmannSoft/Plane/Collision/Operator.lean) — Cutoff collision operator on two-dimensional velocity space

### Plane · Comparison

- [`BoltzmannSoft.Plane.Comparison.Data`](../BoltzmannSoft/Plane/Comparison/Data.lean) — Conservative mild solutions of (1.1)

### Plane · Conservation

- [`BoltzmannSoft.Plane.Conservation.Balance`](../BoltzmannSoft/Plane/Conservation/Balance.lean) — The weighted collision identity of §§2.2–2.3
- [`BoltzmannSoft.Plane.Conservation.Bounds`](../BoltzmannSoft/Plane/Conservation/Bounds.lean) — Control on full characteristics
- [`BoltzmannSoft.Plane.Conservation.Continuation`](../BoltzmannSoft/Plane/Conservation/Continuation.lean) — Conservation, second moments and entropy of the solution
- [`BoltzmannSoft.Plane.Conservation.Exchange`](../BoltzmannSoft/Plane/Conservation/Exchange.lean) — Centre of mass and relative velocity in §2.2
- [`BoltzmannSoft.Plane.Conservation.Invariant`](../BoltzmannSoft/Plane/Conservation/Invariant.lean) — Symmetrising the collision integral in §2.2
- [`BoltzmannSoft.Plane.Conservation.Iteration`](../BoltzmannSoft/Plane/Conservation/Iteration.lean) — Uniform second moments of the Picard iterates
- [`BoltzmannSoft.Plane.Conservation.Law`](../BoltzmannSoft/Plane/Conservation/Law.lean) — Integration of the weighted equation in §2.2
- [`BoltzmannSoft.Plane.Conservation.Limit`](../BoltzmannSoft/Plane/Conservation/Limit.lean) — The gain moment at the fixed point
- [`BoltzmannSoft.Plane.Conservation.Line`](../BoltzmannSoft/Plane/Conservation/Line.lean) — Moving the moment integral to free lines
- [`BoltzmannSoft.Plane.Conservation.LineThreshold`](../BoltzmannSoft/Plane/Conservation/LineThreshold.lean) — The global line threshold in dimension two
- [`BoltzmannSoft.Plane.Conservation.Polar`](../BoltzmannSoft/Plane/Conservation/Polar.lean) — Exchange of incoming and outgoing directions
- [`BoltzmannSoft.Plane.Conservation.Source`](../BoltzmannSoft/Plane/Conservation/Source.lean) — Equality of the accumulated source moments
- [`BoltzmannSoft.Plane.Conservation.Spacetime`](../BoltzmannSoft/Plane/Conservation/Spacetime.lean) — Absolute integrability of the collision terms on spacetime
- [`BoltzmannSoft.Plane.Conservation.Transport`](../BoltzmannSoft/Plane/Conservation/Transport.lean) — Transport and the conserved quantities of the dimension-two remark
- [`BoltzmannSoft.Plane.Conservation.Vector`](../BoltzmannSoft/Plane/Conservation/Vector.lean) — Conservation of vector momentum
- [`BoltzmannSoft.Plane.Conservation.Velocity`](../BoltzmannSoft/Plane/Conservation/Velocity.lean) — Conservation of mass, momentum and kinetic energy

### Plane · Data

- [`BoltzmannSoft.Plane.Data.Analytic`](../BoltzmannSoft/Plane/Data/Analytic.lean) — Analyticity of the initial density in (1.2)
- [`BoltzmannSoft.Plane.Data.Entropy`](../BoltzmannSoft/Plane/Data/Entropy.lean) — Absolute entropy for the planar solution
- [`BoltzmannSoft.Plane.Data.Gaussian`](../BoltzmannSoft/Plane/Data/Gaussian.lean) — Gaussian integrability
- [`BoltzmannSoft.Plane.Data.IntegralTest`](../BoltzmannSoft/Plane/Data/IntegralTest.lean) — Integrable borderline tails of the datum
- [`BoltzmannSoft.Plane.Data.Moments`](../BoltzmannSoft/Plane/Data/Moments.lean) — Mass and both second moments of (1.2)

### Plane · Mild

- [`BoltzmannSoft.Plane.Mild.Attenuation`](../BoltzmannSoft/Plane/Mild/Attenuation.lean) — Damping and signed frequency estimates
- [`BoltzmannSoft.Plane.Mild.Bounds`](../BoltzmannSoft/Plane/Mild/Bounds.lean) — Integrability along each characteristic
- [`BoltzmannSoft.Plane.Mild.Characteristic`](../BoltzmannSoft/Plane/Mild/Characteristic.lean) — The constructed representative is mild on every characteristic
- [`BoltzmannSoft.Plane.Mild.Collision`](../BoltzmannSoft/Plane/Mild/Collision.lean) — Continuity of collisions away from the exceptional time
- [`BoltzmannSoft.Plane.Mild.Continuity`](../BoltzmannSoft/Plane/Mild/Continuity.lean) — Joint continuity and the characteristic derivative
- [`BoltzmannSoft.Plane.Mild.Equation`](../BoltzmannSoft/Plane/Mild/Equation.lean) — The integrated equation on every line
- [`BoltzmannSoft.Plane.Mild.Gain`](../BoltzmannSoft/Plane/Mild/Gain.lean) — Weighted gain along characteristics
- [`BoltzmannSoft.Plane.Mild.General`](../BoltzmannSoft/Plane/Mild/General.lean) — The solution operator on the data in the envelope
- [`BoltzmannSoft.Plane.Mild.Map`](../BoltzmannSoft/Plane/Mild/Map.lean) — Positive mild iteration on the continuation interval
- [`BoltzmannSoft.Plane.Mild.Measurable`](../BoltzmannSoft/Plane/Mild/Measurable.lean) — Measurability and order on the Borel ball
- [`BoltzmannSoft.Plane.Mild.Profiles`](../BoltzmannSoft/Plane/Mild/Profiles.lean) — A common majorant for gain and loss
- [`BoltzmannSoft.Plane.Mild.Radial`](../BoltzmannSoft/Plane/Mild/Radial.lean) — Singular relative speed and the partner Gaussian
- [`BoltzmannSoft.Plane.Mild.SmallData`](../BoltzmannSoft/Plane/Mild/SmallData.lean) — Explicit small-data condition in the dimension-two remark
- [`BoltzmannSoft.Plane.Mild.Time`](../BoltzmannSoft/Plane/Mild/Time.lean) — Time domination and continuity through the focus
- [`BoltzmannSoft.Plane.Mild.WeightedIteration`](../BoltzmannSoft/Plane/Mild/WeightedIteration.lean) — The pointwise weighted iteration for (2.4)

### Plane · Profile

- [`BoltzmannSoft.Plane.Profile.Frequency`](../BoltzmannSoft/Plane/Profile/Frequency.lean) — Exact asymptotic for the planar central frequency
- [`BoltzmannSoft.Plane.Profile.Moving`](../BoltzmannSoft/Plane/Profile/Moving.lean) — Uniform profile on planar moving slabs
- [`BoltzmannSoft.Plane.Profile.Ray`](../BoltzmannSoft/Plane/Profile/Ray.lean) — The central radial profile in dimension two

### Plane · Singularity

- [`BoltzmannSoft.Plane.Singularity.ArcMass`](../BoltzmannSoft/Plane/Singularity/ArcMass.lean) — Angular mass of the two shrinking arcs
- [`BoltzmannSoft.Plane.Singularity.Density`](../BoltzmannSoft/Plane/Singularity/Density.lean) — Divergence of the planar density at the focus
- [`BoltzmannSoft.Plane.Singularity.Solution`](../BoltzmannSoft/Plane/Singularity/Solution.lean) — Pointwise singularity in dimension two

## Verification

The separate report imports both the library and the proved standalone theorem. It is run by the audit script.

- [`BoltzmannSoft.AxiomAudit`](../BoltzmannSoft/AxiomAudit.lean) — Axiom audit for Theorem 1 and Remarks 2–4
