# Module map

The library imports each proof module directly in [`Boltzmann.lean`](../Boltzmann.lean).
This page groups modules by their main use. Within each group, dependencies
come before the results that use them. A file can provide lemmas for several
sections. The [correspondence table](../CORRESPONDENCE.md) gives the other
direction, from manuscript claims to individual Lean declarations.

## Shape of the proof

```mermaid
flowchart TD
  A["§1 · Kernel, datum and weights"] --> B["§2 · Angular cancellation and radial rate"]
  A --> G["§3 · Bounds along characteristics"]
  G --> C["§4 · Regularised existence and uniform estimates"]
  C --> D["§5 · Compactness and the equation"]
  D --> E["Moments, smoothness and mixed estimates"]
  E --> F["Theorem 1"]
  B --> F
  F --> H["Averaged singularity and time Sobolev threshold"]
  E --> U["§6 · Uniqueness"]
  B --> S["§6 · Schwartz approximations"]
  E --> S
  F --> T["Physical-angle statement"]
  S --> T
  U --> T
  T --> V["Solution.lean"]
  A --> W["Signed integration on the full sphere"]
  T --> X["Theorem 1 and §6 on the full sphere"]
  W --> X
```

The singularity argument takes estimates as hypotheses. Its application to
an actual solution comes after the compactness and time-regularity arguments.
The formal proof has no dependence on the standalone comparator input.

## §1 · The equation and Theorem 1

### Conventions, equation and theorem statement

- [`Boltzmann.Conventions`](../Boltzmann/Conventions.lean) — Conventions for the focusing problem.
- [`Boltzmann.Derivatives`](../Boltzmann/Derivatives.lean) — Time and phase derivatives on the slab.
- [`Boltzmann.Parameters`](../Boltzmann/Parameters.lean) — Exponent bookkeeping for kinetic focusing.
- [`Boltzmann.Estimates`](../Boltzmann/Estimates.lean) — The two quantitative clauses of the main theorem.
- [`Boltzmann.Equation`](../Boltzmann/Equation.lean) — The collision equation at ordinary times and through the focus.
- [`Boltzmann.Main`](../Boltzmann/Main.lean) — Theorems of the manuscript.

### Folded angular measures

- [`Boltzmann.Angular.Law`](../Boltzmann/Angular/Law.lean) — The angular law and its regularisation.
- [`Boltzmann.Angular.Density`](../Boltzmann/Angular/Density.lean) — The half-angle density.
- [`Boltzmann.Angular.Examples`](../Boltzmann/Angular/Examples.lean) — Angular laws in both regimes.
- [`Boltzmann.Angular.Representative`](../Boltzmann/Angular/Representative.lean) — Folded densities up to null sets.

### Spherical area, azimuth and symmetrisation

- [`Boltzmann.Angular.Area.Determination`](../Boltzmann/Angular/Area/Determination.lean) — Determination of the latitude law.
- [`Boltzmann.Angular.Area.Symmetry`](../Boltzmann/Angular/Area/Symmetry.lean) — Reflection identities for a sphere coordinate.
- [`Boltzmann.Angular.Area.Moments`](../Boltzmann/Angular/Area/Moments.lean) — Coordinate moments of the uniform sphere law.
- [`Boltzmann.Angular.Area.Latitude`](../Boltzmann/Angular/Area/Latitude.lean) — The sphere-coordinate law in dimension three.
- [`Boltzmann.Angular.Area.Coordinates`](../Boltzmann/Angular/Area/Coordinates.lean) — Coordinates with respect to the incoming axis.
- [`Boltzmann.Angular.Area.Band`](../Boltzmann/Angular/Area/Band.lean) — Azimuth in a prescribed latitude band.
- [`Boltzmann.Angular.Area.Integration`](../Boltzmann/Angular/Area/Integration.lean) — Surface area as an angular integral.
- [`Boltzmann.Angular.Area.Folded`](../Boltzmann/Angular/Area/Folded.lean) — The original folded differential cross section.
- [`Boltzmann.Angular.Area.Symmetrisation`](../Boltzmann/Angular/Area/Symmetrisation.lean) — Exchange of the outgoing velocities.

### Analytic data, finite energy and function spaces

- [`Boltzmann.Data.Analytic`](../Boltzmann/Data/Analytic.lean) — Positivity and analyticity of the tilted Gaussian.
- [`Boltzmann.Data.RapidDef`](../Boltzmann/Data/RapidDef.lean) — Rapid phase decay.
- [`Boltzmann.Data.Statements`](../Boltzmann/Data/Statements.lean) — Phase moments and Sobolev norms.
- [`Boltzmann.Data.Tail`](../Boltzmann/Data/Tail.lean) — The velocity integral for the focusing data.
- [`Boltzmann.Data.Gaussian`](../Boltzmann/Data/Gaussian.lean) — Completing the square and controlling the free density.
- [`Boltzmann.Data.Energy`](../Boltzmann/Data/Energy.lean) — The exact energy threshold.
- [`Boltzmann.Data.Datum`](../Boltzmann/Data/Datum.lean) — Local Gaussian decay and integrability of the initial datum.

### Specific laws, exact tails and Maxwellian comparisons

- [`Boltzmann.Applications.Compression`](../Boltzmann/Applications/Compression.lean) — The unweighted compression and the obstruction to a positive density bound.
- [`Boltzmann.Applications.HardSpheres`](../Boltzmann/Applications/HardSpheres.lean) — Hard spheres with a logarithmically singular third time derivative.
- [`Boltzmann.Applications.Rates`](../Boltzmann/Applications/Rates.lean) — Examples of singular orders and rates from §1.
- [`Boltzmann.Applications.VelocityWeights`](../Boltzmann/Applications/VelocityWeights.lean) — Polynomial velocity weights uniform in position.

## §2 · The singularity at time one

### Scattering, invariances and the change of variables

- [`Boltzmann.Collision.Isotropic`](../Boltzmann/Collision/Isotropic.lean) — Uniqueness of an invariant probability on one orbit.
- [`Boltzmann.Collision.Azimuth`](../Boltzmann/Collision/Azimuth.lean) — The azimuthal probability measure.
- [`Boltzmann.Collision.Frames`](../Boltzmann/Collision/Frames.lean) — The law of the orthonormal pair.
- [`Boltzmann.Collision.Operator`](../Boltzmann/Collision/Operator.lean) — Collisions, angular truncations and the Carleman formula.
- [`Boltzmann.Collision.Polar`](../Boltzmann/Collision/Polar.lean) — Polar coordinates with a normalised direction in velocity space.
- [`Boltzmann.Collision.Rotation`](../Boltzmann/Collision/Rotation.lean) — Half-angle and pre-postcollisional transformations.
- [`Boltzmann.Collision.Exchange`](../Boltzmann/Collision/Exchange.lean) — Exchanging perpendicular integration variables.
- [`Boltzmann.Collision.Gain`](../Boltzmann/Collision/Gain.lean) — The gain at a fixed angle.
- [`Boltzmann.Collision.Measure`](../Boltzmann/Collision/Measure.lean) — Collision measure and integration order.
- [`Boltzmann.Collision.PrePost`](../Boltzmann/Collision/PrePost.lean) — Collision symmetries for pair observables.
- [`Boltzmann.Collision.Change`](../Boltzmann/Collision/Change.lean) — Angular integration of the Carleman transformation.
- [`Boltzmann.Collision.Event`](../Boltzmann/Collision/Event.lean) — The measure on collision events.
- [`Boltzmann.Collision.Scattering`](../Boltzmann/Collision/Scattering.lean) — From finite scattering to integrable gain and loss.
- [`Boltzmann.Collision.Testing`](../Boltzmann/Collision/Testing.lean) — Testing by one-particle observables.
- [`Boltzmann.Collision.Carleman`](../Boltzmann/Collision/Carleman.lean) — Carleman representation for finite scattering.
- [`Boltzmann.Collision.Weak`](../Boltzmann/Collision/Weak.lean) — The weak form of the finite angular mass operator.
- [`Boltzmann.Collision.Truncation`](../Boltzmann/Collision/Truncation.lean) — Removal of the angular truncation.

### Angular cancellation and the slow factor

- [`Boltzmann.Angular.Weight`](../Boltzmann/Angular/Weight.lean) — Comparing the angular scale with radial powers.
- [`Boltzmann.Angular.Taylor`](../Boltzmann/Angular/Taylor.lean) — Azimuthal cancellation for phase-space functions.
- [`Boltzmann.Angular.Integral`](../Boltzmann/Angular/Integral.lean) — Integration against the angular density.
- [`Boltzmann.Angular.Tail`](../Boltzmann/Angular/Tail.lean) — Mass away from the pole.
- [`Boltzmann.Angular.Cancellation`](../Boltzmann/Angular/Cancellation.lean) — Integrated cancellation scale.
- [`Boltzmann.Angular.Convergence`](../Boltzmann/Angular/Convergence.lean) — Angular limits and positive mass.
- [`Boltzmann.Angular.Increment`](../Boltzmann/Angular/Increment.lean) — Bounds on the angular increment.
- [`Boltzmann.Angular.Phase`](../Boltzmann/Angular/Phase.lean) — Local bounds from the phase estimates.
- [`Boltzmann.Angular.Finite`](../Boltzmann/Angular/Finite.lean) — Finiteness for truncated angular kernels.
- [`Boltzmann.Angular.Profile`](../Boltzmann/Angular/Profile.lean) — The strict sign for the free profile.
- [`Boltzmann.Angular.Time`](../Boltzmann/Angular/Time.lean) — Time derivatives of the slow term.
- [`Boltzmann.Angular.Sign`](../Boltzmann/Angular/Sign.lean) — The sign of J on the tail.

### Tilted Gaussian, leading term and error terms

- [`Boltzmann.Fast.Hermite`](../Boltzmann/Fast/Hermite.lean) — The Hermite factors for the tilted Gaussian.
- [`Boltzmann.Fast.Formula`](../Boltzmann/Fast/Formula.lean) — Exact time derivatives of the free profile.
- [`Boltzmann.Fast.Tail`](../Boltzmann/Fast/Tail.lean) — Sign and size of the incoming tail.
- [`Boltzmann.Fast.Upper`](../Boltzmann/Fast/Upper.lean) — Global upper bound for the fast-particle derivatives.
- [`Boltzmann.Fast.Majorant`](../Boltzmann/Fast/Majorant.lean) — Pointwise majorants for the differentiated collision integrals.
- [`Boltzmann.Fast.Integration`](../Boltzmann/Fast/Integration.lean) — Integrable majorants in velocity space.
- [`Boltzmann.Fast.Differentiate`](../Boltzmann/Fast/Differentiate.lean) — Differentiation of the collision integral in time.
- [`Boltzmann.Fast.Principal`](../Boltzmann/Fast/Principal.lean) — Signed contribution with all derivatives on the fast particle.
- [`Boltzmann.Fast.Errors`](../Boltzmann/Fast/Errors.lean) — Lower-order terms and absorption.
- [`Boltzmann.Fast.Collision`](../Boltzmann/Fast/Collision.lean) — Growth of the differentiated Boltzmann collision integral.
- [`Boltzmann.Fast.Blowup`](../Boltzmann/Fast/Blowup.lean) — Theorem 1(iii) from the solution estimates.
- [`Boltzmann.Fast.Leading`](../Boltzmann/Fast/Leading.lean) — Combining the two leading terms at every order.

### Sharp rates, averaging and the threshold in time

- [`Boltzmann.Radial.Weak`](../Boltzmann/Radial/Weak.lean) — Weak time derivatives on the open unit interval.
- [`Boltzmann.Radial.Rate`](../Boltzmann/Radial/Rate.lean) — The singular rate and its scaling.
- [`Boltzmann.Radial.Tests`](../Boltzmann/Radial/Tests.lean) — Averaging in a small phase neighbourhood.
- [`Boltzmann.Radial.Core`](../Boltzmann/Radial/Core.lean) — The radial integral below the focusing scale.
- [`Boltzmann.Radial.Diagonal`](../Boltzmann/Radial/Diagonal.lean) — The diagonal choice of amplitude.
- [`Boltzmann.Radial.Time`](../Boltzmann/Radial/Time.lean) — Time integration and the sharp power threshold.
- [`Boltzmann.Radial.Smooth`](../Boltzmann/Radial/Smooth.lean) — Joint regularity for integration against phase tests.
- [`Boltzmann.Radial.Tail`](../Boltzmann/Radial/Tail.lean) — The full weighted radial estimate.
- [`Boltzmann.Radial.Trace`](../Boltzmann/Radial/Trace.lean) — A trace with a prescribed singular derivative.
- [`Boltzmann.Radial.Space`](../Boltzmann/Radial/Space.lean) — Radial estimates in velocity space.
- [`Boltzmann.Radial.Average`](../Boltzmann/Radial/Average.lean) — The averaged singularity and the pointwise modulus.
- [`Boltzmann.Radial.Examples`](../Boltzmann/Radial/Examples.lean) — Orders, examples and the failure of time `H^{k+1}`.
- [`Boltzmann.Radial.Sharpness`](../Boltzmann/Radial/Sharpness.lean) — Sharp order of the time singularity.
- [`Boltzmann.Radial.Consequences`](../Boltzmann/Radial/Consequences.lean) — Applications of the focusing estimates.
- [`Boltzmann.Radial.Joint`](../Boltzmann/Radial/Joint.lean) — Exact joint differentiability at the focus.

## §3 · Estimates along characteristics

### Characteristic weights, ordinary and large jumps

- [`Boltzmann.Geometry.Basic`](../Boltzmann/Geometry/Basic.lean) — Scales and orthogonal jumps.
- [`Boltzmann.Geometry.IntegralBound`](../Boltzmann/Geometry/IntegralBound.lean) — Bounds for nonnegative integrals.
- [`Boltzmann.Geometry.Time`](../Boltzmann/Geometry/Time.lean) — The scalar primitive in the characteristic weight.
- [`Boltzmann.Geometry.Convolution`](../Boltzmann/Geometry/Convolution.lean) — Spatial convolution on the time slab.
- [`Boltzmann.Geometry.Phi`](../Boltzmann/Geometry/Phi.lean) — Coercive primitive on free lines.
- [`Boltzmann.Geometry.OrdinaryPointwise`](../Boltzmann/Geometry/OrdinaryPointwise.lean) — Pointwise majorants for the ordinary estimate.
- [`Boltzmann.Geometry.Velocity`](../Boltzmann/Geometry/Velocity.lean) — Velocity regularity of the characteristic barrier.
- [`Boltzmann.Geometry.Plane`](../Boltzmann/Geometry/Plane.lean) — Polar coordinates in the perpendicular plane.
- [`Boltzmann.Geometry.Ordinary`](../Boltzmann/Geometry/Ordinary.lean) — Ordinary weighted collision estimate.
- [`Boltzmann.Geometry.PlaneTail`](../Boltzmann/Geometry/PlaneTail.lean) — A uniform integral in every perpendicular plane.
- [`Boltzmann.Geometry.CutoffLine`](../Boltzmann/Geometry/CutoffLine.lean) — Spatial decay along a free line.
- [`Boltzmann.Geometry.LargeDefs`](../Boltzmann/Geometry/LargeDefs.lean) — The large-jump integral.
- [`Boltzmann.Geometry.AngularMajorant`](../Boltzmann/Geometry/AngularMajorant.lean) — Angular density and the spatial-drop plane integral.
- [`Boltzmann.Geometry.CutoffPolar`](../Boltzmann/Geometry/CutoffPolar.lean) — Uniform jump direction at a fixed angle.
- [`Boltzmann.Geometry.Kinetic`](../Boltzmann/Geometry/Kinetic.lean) — Integration of kinetic majorants.
- [`Boltzmann.Geometry.LargeLine`](../Boltzmann/Geometry/LargeLine.lean) — Changing the order of integration along a characteristic.
- [`Boltzmann.Geometry.LargeSplit`](../Boltzmann/Geometry/LargeSplit.lean) — Splitting the large jumps.
- [`Boltzmann.Geometry.RadialTail`](../Boltzmann/Geometry/RadialTail.lean) — A radial tail with uniform mass.
- [`Boltzmann.Geometry.VelocityExchange`](../Boltzmann/Geometry/VelocityExchange.lean) — Perpendicular exchange in the velocity-drop region.
- [`Boltzmann.Geometry.SpatialDrop`](../Boltzmann/Geometry/SpatialDrop.lean) — Spatial drop without velocity drop.
- [`Boltzmann.Geometry.CutoffWeight`](../Boltzmann/Geometry/CutoffWeight.lean) — Time integral at fixed incoming velocity and jump.
- [`Boltzmann.Geometry.Broad`](../Boltzmann/Geometry/Broad.lean) — The part controlled by the ordinary estimate.
- [`Boltzmann.Geometry.PlaneEnvelope`](../Boltzmann/Geometry/PlaneEnvelope.lean) — Integrating radial and planar majorants.
- [`Boltzmann.Geometry.VelocityInterpolation`](../Boltzmann/Geometry/VelocityInterpolation.lean) — Interpolation in the exchanged radial variable.
- [`Boltzmann.Geometry.VelocityWeight`](../Boltzmann/Geometry/VelocityWeight.lean) — Kinetic powers in the velocity-drop region.
- [`Boltzmann.Geometry.CutoffKinetic`](../Boltzmann/Geometry/CutoffKinetic.lean) — Two kinetic estimates in the cutoff case.
- [`Boltzmann.Geometry.VelocityInner`](../Boltzmann/Geometry/VelocityInner.lean) — Velocity drop, the inner integral.
- [`Boltzmann.Geometry.CutoffAngle`](../Boltzmann/Geometry/CutoffAngle.lean) — Cutoff estimates uniform in the angle.
- [`Boltzmann.Geometry.VelocityDrop`](../Boltzmann/Geometry/VelocityDrop.lean) — Velocity drop, integration in the jump.
- [`Boltzmann.Geometry.LargeCutoff`](../Boltzmann/Geometry/LargeCutoff.lean) — Large jumps for a finite angular law.
- [`Boltzmann.Geometry.LargeNoncutoff`](../Boltzmann/Geometry/LargeNoncutoff.lean) — Large jumps for the non-cutoff law.
- [`Boltzmann.Geometry.Envelope`](../Boltzmann/Geometry/Envelope.lean) — The common envelope in the two angular regimes.
- [`Boltzmann.Geometry.Estimates`](../Boltzmann/Geometry/Estimates.lean) — Estimates along characteristics.

## §4 · Uniform construction

### Uniform initial word estimates

- [`Boltzmann.Limit.InitialAlgebra`](../Boltzmann/Limit/InitialAlgebra.lean) — Polynomial coefficients of commuted initial data.
- [`Boltzmann.Limit.InitialProfile`](../Boltzmann/Limit/InitialProfile.lean) — Commuted free profile, including Gaussian truncations.
- [`Boltzmann.Limit.InitialDecay`](../Boltzmann/Limit/InitialDecay.lean) — Absorption of the polynomial coefficients of the datum.
- [`Boltzmann.Limit.InitialData`](../Boltzmann/Limit/InitialData.lean) — The initial word estimates in §4.

### Fixed regularisation and continuation

- [`Boltzmann.Existence.Picard`](../Boltzmann/Existence/Picard.lean) — Picard iteration with an exponential time weight.
- [`Boltzmann.Existence.Mild`](../Boltzmann/Existence/Mild.lean) — Finite angular mass dynamics.
- [`Boltzmann.Existence.Clip`](../Boltzmann/Existence/Clip.lean) — Localising the collision map in the weighted space.
- [`Boltzmann.Existence.Forcing`](../Boltzmann/Existence/Forcing.lean) — The collision source in the Picard iteration.
- [`Boltzmann.Existence.Localized`](../Boltzmann/Existence/Localized.lean) — Nonnegative solutions of the localised equation.
- [`Boltzmann.Existence.Continuation`](../Boltzmann/Existence/Continuation.lean) — Continuation of the finite angular mass solutions.

### Propagation of phase smoothness and transport fields

- [`Boltzmann.Limit.Kernel`](../Boltzmann/Limit/Kernel.lean) — Fixed-kernel estimates used to propagate smoothness in §4.
- [`Boltzmann.Limit.Slab`](../Boltzmann/Limit/Slab.lean) — Weighted calculus on short time intervals.
- [`Boltzmann.Limit.Expansion`](../Boltzmann/Limit/Expansion.lean) — The iterated commutator in §4.
- [`Boltzmann.Limit.Step`](../Boltzmann/Limit/Step.lean) — Integration along free characteristics.
- [`Boltzmann.Limit.Order`](../Boltzmann/Limit/Order.lean) — Total order of the collision commutators.
- [`Boltzmann.Limit.StepCommute`](../Boltzmann/Limit/StepCommute.lean) — Commutation through the integral along free lines.
- [`Boltzmann.Limit.Iteration`](../Boltzmann/Limit/Iteration.lean) — Uniform control of the smooth Picard iterates.
- [`Boltzmann.Limit.FieldSegment`](../Boltzmann/Limit/FieldSegment.lean) — The Taylor remainder controlled by increments of the top words.
- [`Boltzmann.Limit.Approximation`](../Boltzmann/Limit/Approximation.lean) — Approximation of the fixed-kernel solution by smooth iterates.
- [`Boltzmann.Limit.WordContinuity`](../Boltzmann/Limit/WordContinuity.lean) — Joint continuity of the commuted fields.
- [`Boltzmann.Limit.Propagation`](../Boltzmann/Limit/Propagation.lean) — Fixed-kernel propagation on the interval of existence.
- [`Boltzmann.Limit.FieldGlaeser`](../Boltzmann/Limit/FieldGlaeser.lean) — Glaeser estimate along the transport fields.
- [`Boltzmann.Limit.LowerOrder`](../Boltzmann/Limit/LowerOrder.lean) — Absorption of lower-order terms in the comparison estimate.
- [`Boltzmann.Limit.CrossOrder`](../Boltzmann/Limit/CrossOrder.lean) — Top-order increments in the commutator remainder.

### Angular estimates for the induction

- [`Boltzmann.Angular.Regularisation`](../Boltzmann/Angular/Regularisation.lean) — The angular regularisation.
- [`Boltzmann.Angular.WeightedJump`](../Boltzmann/Angular/WeightedJump.lean) — The small-jump estimate with separate coefficients.
- [`Boltzmann.Angular.WeightedCost`](../Boltzmann/Angular/WeightedCost.lean) — Weighted cost of the lower-order commutator.
- [`Boltzmann.Angular.Absorption`](../Boltzmann/Angular/Absorption.lean) — The commutator with N−2 derivatives on the second factor.
- [`Boltzmann.Angular.WordEnergy`](../Boltzmann/Angular/WordEnergy.lean) — Squared length of a vector of commuted solutions.
- [`Boltzmann.Angular.WordBarrier`](../Boltzmann/Angular/WordBarrier.lean) — Closing the barrier estimate for a finite family of words.

### Principal, reverse and cross terms

- [`Boltzmann.Geometry.Offset`](../Boltzmann/Geometry/Offset.lean) — Odd terms in the fixed collision sample.
- [`Boltzmann.Geometry.PrincipalFrequency`](../Boltzmann/Geometry/PrincipalFrequency.lean) — Fixed-regularisation frequency for the principal estimate.
- [`Boltzmann.Geometry.PrincipalSample`](../Boltzmann/Geometry/PrincipalSample.lean) — Integrating the vector pairing and the dissipation.
- [`Boltzmann.Geometry.PrincipalBalance`](../Boltzmann/Geometry/PrincipalBalance.lean) — Removing the linear term in the squared barrier.
- [`Boltzmann.Geometry.CrossAbsorb`](../Boltzmann/Geometry/CrossAbsorb.lean) — Absorbing the segment remainder under the regularised measure.
- [`Boltzmann.Geometry.PrincipalPoint`](../Boltzmann/Geometry/PrincipalPoint.lean) — Pointwise estimates for the compensated principal term.
- [`Boltzmann.Geometry.CrossTerms`](../Boltzmann/Geometry/CrossTerms.lean) — The coefficient error and complementary jumps in the cross estimate.
- [`Boltzmann.Geometry.PrincipalUniform`](../Boltzmann/Geometry/PrincipalUniform.lean) — The uniform part of the principal estimate.
- [`Boltzmann.Geometry.Principal`](../Boltzmann/Geometry/Principal.lean) — The principal inequality for the regularised equation.
- [`Boltzmann.Geometry.Reverse`](../Boltzmann/Geometry/Reverse.lean) — The vector estimate in the reverse slot.
- [`Boltzmann.Geometry.CrossProduct`](../Boltzmann/Geometry/CrossProduct.lean) — The dissipative cross estimate for ordered transport fields.

### Absorption and induction in the derivative order

- [`Boltzmann.Fast.Vector`](../Boltzmann/Fast/Vector.lean) — Dimension-independent leading term estimate.
- [`Boltzmann.Fast.Absorb`](../Boltzmann/Fast/Absorb.lean) — Summing all commutator remainders in the barrier estimate.
- [`Boltzmann.Fast.Bootstrap`](../Boltzmann/Fast/Bootstrap.lean) — Closing the noncutoff induction in Proposition 3.

### Bilinear estimates and Proposition 3

- [`Boltzmann.Construction.Comparison`](../Boltzmann/Construction/Comparison.lean) — Comparison along noncompact families of characteristics.
- [`Boltzmann.Construction.Coefficients`](../Boltzmann/Construction/Coefficients.lean) — Uniform radial coefficient estimates.
- [`Boltzmann.Construction.Glaeser`](../Boltzmann/Construction/Glaeser.lean) — A local Glaeser estimate.
- [`Boltzmann.Construction.RadialControl`](../Boltzmann/Construction/RadialControl.lean) — Common radial bounds for the gain and loss terms.
- [`Boltzmann.Construction.Fields`](../Boltzmann/Construction/Fields.lean) — Transport fields and their ordered words.
- [`Boltzmann.Construction.Principal`](../Boltzmann/Construction/Principal.lean) — Dissipation at the highest derivative order.
- [`Boltzmann.Construction.Regular`](../Boltzmann/Construction/Regular.lean) — The regularised operators.
- [`Boltzmann.Construction.PhaseExpansion`](../Boltzmann/Construction/PhaseExpansion.lean) — Recovering ordinary phase derivatives from transport words.
- [`Boltzmann.Construction.Barrier`](../Boltzmann/Construction/Barrier.lean) — Transport of the comparison barrier.
- [`Boltzmann.Construction.Uniform`](../Boltzmann/Construction/Uniform.lean) — Consequences of the word estimates.
- [`Boltzmann.Construction.BarrierVelocity`](../Boltzmann/Construction/BarrierVelocity.lean) — Velocity derivatives of the exponential barrier.
- [`Boltzmann.Construction.Rescaling`](../Boltzmann/Construction/Rescaling.lean) — Rescaling the regularised angular law.
- [`Boltzmann.Construction.Compactness`](../Boltzmann/Construction/Compactness.lean) — From uniform bounds to the hypotheses of the compactness argument.
- [`Boltzmann.Construction.Cross`](../Boltzmann/Construction/Cross.lean) — Absorption of the cross term.
- [`Boltzmann.Construction.Difference`](../Boltzmann/Construction/Difference.lean) — Azimuthal cancellation at small displacements.
- [`Boltzmann.Construction.Weight`](../Boltzmann/Construction/Weight.lean) — The weight E for both angular laws.
- [`Boltzmann.Construction.Weights`](../Boltzmann/Construction/Weights.lean) — The factors of V in the bilinear bound.
- [`Boltzmann.Construction.Sample`](../Boltzmann/Construction/Sample.lean) — A fixed product measure for the regularised integrals.
- [`Boltzmann.Construction.Cost`](../Boltzmann/Construction/Cost.lean) — Absolute integrals after azimuthal cancellation.
- [`Boltzmann.Construction.Continuity`](../Boltzmann/Construction/Continuity.lean) — Continuity and bilinearity for the fixed regularisation.
- [`Boltzmann.Construction.Dissipation`](../Boltzmann/Construction/Dissipation.lean) — The vector of words and its dissipative quadratic form.
- [`Boltzmann.Construction.SmallJump`](../Boltzmann/Construction/SmallJump.lean) — The small-jump part of the weighted bilinear estimate.
- [`Boltzmann.Construction.Dilation`](../Boltzmann/Construction/Dilation.lean) — Uniform domination during changes of variables.
- [`Boltzmann.Construction.Gradient`](../Boltzmann/Construction/Gradient.lean) — Phase gradients at fixed regularisation.
- [`Boltzmann.Construction.Compression`](../Boltzmann/Construction/Compression.lean) — Compressing a jump in the quadratic form.
- [`Boltzmann.Construction.FlowTerm`](../Boltzmann/Construction/FlowTerm.lean) — The commuted integrand at fixed angular mass.
- [`Boltzmann.Construction.Commute`](../Boltzmann/Construction/Commute.lean) — Commutation of a transport field with the regularised collision operator.
- [`Boltzmann.Construction.SegmentDissipation`](../Boltzmann/Construction/SegmentDissipation.lean) — The segment increment is controlled by the packet dissipation.
- [`Boltzmann.Construction.Masks`](../Boltzmann/Construction/Masks.lean) — Small and large jumps on the fixed product space.
- [`Boltzmann.Construction.Fixed`](../Boltzmann/Construction/Fixed.lean) — Fixed-n operator theorem.
- [`Boltzmann.Construction.CrossMoments`](../Boltzmann/Construction/CrossMoments.lean) — The small factor in the cross term.
- [`Boltzmann.Construction.Bilinear`](../Boltzmann/Construction/Bilinear.lean) — Weighted bilinear estimate for transport words.
- [`Boltzmann.Construction.CrossTail`](../Boltzmann/Construction/CrossTail.lean) — Absolute estimate off the small cross region.
- [`Boltzmann.Construction.Development`](../Boltzmann/Construction/Development.lean) — Uniform estimates on an arbitrary interval of regularised existence.
- [`Boltzmann.Construction.RealWeights`](../Boltzmann/Construction/RealWeights.lean) — Real velocity powers in the bilinear estimate.
- [`Boltzmann.Construction.Advance`](../Boltzmann/Construction/Advance.lean) — Advancing an integral bootstrap uniformly in phase.
- [`Boltzmann.Construction.Model`](../Boltzmann/Construction/Model.lean) — A common choice of constants for all velocity truncations.
- [`Boltzmann.Construction.Orders`](../Boltzmann/Construction/Orders.lean) — Uniform estimates through a bounded word order.
- [`Boltzmann.Construction.Compensated`](../Boltzmann/Construction/Compensated.lean) — Integrability after averaging in azimuth.
- [`Boltzmann.Construction.RealPowers`](../Boltzmann/Construction/RealPowers.lean) — Uniform weighted bilinear estimates with real powers.
- [`Boltzmann.Construction.CrossSplit`](../Boltzmann/Construction/CrossSplit.lean) — Subtracting the linear variation in the cross terms.
- [`Boltzmann.Construction.Cutoff`](../Boltzmann/Construction/Cutoff.lean) — Uniform propagation in the cutoff case.
- [`Boltzmann.Construction.IntegrableBilinear`](../Boltzmann/Construction/IntegrableBilinear.lean) — Convergence and bounds for the bilinear collision integral.
- [`Boltzmann.Construction.Family`](../Boltzmann/Construction/Family.lean) — Existence on the full slab and uniform families.
- [`Boltzmann.Construction.IntegrableWords`](../Boltzmann/Construction/IntegrableWords.lean) — The two-word bilinear estimate with convergence.
- [`Boltzmann.Construction.CrossOrder`](../Boltzmann/Construction/CrossOrder.lean) — Absorbing the highest cross terms.
- [`Boltzmann.Construction.Noncutoff`](../Boltzmann/Construction/Noncutoff.lean) — The noncutoff uniform estimates.
- [`Boltzmann.Construction.All`](../Boltzmann/Construction/All.lean) — Uniform estimates for either angular law.
- [`Boltzmann.Construction.Proposition`](../Boltzmann/Construction/Proposition.lean) — Proposition 3 (`prop:uniform`), estimates uniform in the regularisation.

### Gaussian alternative under cutoff

- [`Boltzmann.Geometry.GaussianWeight`](../Boltzmann/Geometry/GaussianWeight.lean) — The Gaussian alternative in the cutoff estimate.
- [`Boltzmann.Geometry.GaussianInitial`](../Boltzmann/Geometry/GaussianInitial.lean) — Gaussian estimates for the initial ordered words.
- [`Boltzmann.Geometry.GaussianIntegral`](../Boltzmann/Geometry/GaussianIntegral.lean) — Gaussian integral for the cutoff comparison.
- [`Boltzmann.Geometry.GaussianRate`](../Boltzmann/Geometry/GaussianRate.lean) — The common collision rate for Gaussian comparison.
- [`Boltzmann.Geometry.GaussianEnvelope`](../Boltzmann/Geometry/GaussianEnvelope.lean) — A common characteristic weight for both cutoff envelopes.
- [`Boltzmann.Geometry.GaussianPair`](../Boltzmann/Geometry/GaussianPair.lean) — Separating Gaussian and polynomial factors in a collision pair.
- [`Boltzmann.Geometry.GaussianCost`](../Boltzmann/Geometry/GaussianCost.lean) — Absolute cutoff estimate with a Gaussian component.
- [`Boltzmann.Geometry.GaussianAdvance`](../Boltzmann/Geometry/GaussianAdvance.lean) — Integrating the comparison with a polynomial error.
- [`Boltzmann.Geometry.GaussianExpansion`](../Boltzmann/Geometry/GaussianExpansion.lean) — The commutator expansion with Gaussian bounds.
- [`Boltzmann.Geometry.GaussianPropagation`](../Boltzmann/Geometry/GaussianPropagation.lean) — Uniform Gaussian estimates in the cutoff case.
- [`Boltzmann.Geometry.GaussianInduction`](../Boltzmann/Geometry/GaussianInduction.lean) — A single threshold for Gaussian estimates at all word orders.
- [`Boltzmann.Geometry.GaussianUniform`](../Boltzmann/Geometry/GaussianUniform.lean) — Gaussian variant of Proposition 3.

## §5 · Passage to the limit and time regularity

### Subsequences, increments and identification of derivatives

- [`Boltzmann.Limit.Bounds`](../Boltzmann/Limit/Bounds.lean) — Transport bounds for compactness.
- [`Boltzmann.Limit.Increments`](../Boltzmann/Limit/Increments.lean) — Continuity along characteristics in §5.
- [`Boltzmann.Limit.Equicontinuity`](../Boltzmann/Limit/Equicontinuity.lean) — Equicontinuity of the phase derivatives in §5.
- [`Boltzmann.Limit.Subsequence`](../Boltzmann/Limit/Subsequence.lean) — The simultaneous subsequence in §5.
- [`Boltzmann.Limit.Coefficient`](../Boltzmann/Limit/Coefficient.lean) — An integrable transport coefficient for either angular law.
- [`Boltzmann.Limit.Identify`](../Boltzmann/Limit/Identify.lean) — Identification of all limiting phase derivatives in §5.
- [`Boltzmann.Limit.Compactness`](../Boltzmann/Limit/Compactness.lean) — Passage of the initial condition and phase bounds to the limit.
- [`Boltzmann.Limit.Words`](../Boltzmann/Limit/Words.lean) — Compactness with the ordered fields of §4.
- [`Boltzmann.Limit.Weight`](../Boltzmann/Limit/Weight.lean) — The geometric weight meets the compactness requirements.
- [`Boltzmann.Limit.Pointwise`](../Boltzmann/Limit/Pointwise.lean) — The pointwise form of the Boltzmann equation.
- [`Boltzmann.Limit.Eulerian`](../Boltzmann/Limit/Eulerian.lean) — The Eulerian equation in the original scattering variables.

### Passage of the collision operator

- [`Boltzmann.Passage.Outside`](../Boltzmann/Passage/Outside.lean) — Extra partner decay off the focusing slice.
- [`Boltzmann.Passage.Radial`](../Boltzmann/Passage/Radial.lean) — A uniform radial estimate for the limit.
- [`Boltzmann.Passage.Domination`](../Boltzmann/Passage/Domination.lean) — Joint domination in partner and angular variables.
- [`Boltzmann.Passage.Convergence`](../Boltzmann/Passage/Convergence.lean) — Convergence of collision integrals away from the focus.
- [`Boltzmann.Passage.Line`](../Boltzmann/Passage/Line.lean) — Classical evolution on each side of the focus.
- [`Boltzmann.Passage.Sequence`](../Boltzmann/Passage/Sequence.lean) — Sequences of regularised solutions.
- [`Boltzmann.Passage.Solves`](../Boltzmann/Passage/Solves.lean) — Passing to the nonlinear equation.
- [`Boltzmann.Passage.Local`](../Boltzmann/Passage/Local.lean) — Locally uniform convergence of the collision sources.

### Estimates on pairs of incoming particles

- [`Boltzmann.Geometry.PairKinetic`](../Boltzmann/Geometry/PairKinetic.lean) — A velocity majorant for the symmetric weak form.
- [`Boltzmann.Geometry.PairSpatial`](../Boltzmann/Geometry/PairSpatial.lean) — A spatial pair estimate on the time slab.
- [`Boltzmann.Geometry.Pair`](../Boltzmann/Geometry/Pair.lean) — Integrable majorant for the symmetric weak formulation.

### Weak formulation in scattering coordinates

- [`Boltzmann.Angular.Weak.Remainder`](../Boltzmann/Angular/Weak/Remainder.lean) — Averaged Taylor estimate for spacetime test functions.
- [`Boltzmann.Angular.Weak.Angle`](../Boltzmann/Angular/Weak/Angle.lean) — Integrable angular increments in the symmetric weak formulation.
- [`Boltzmann.Angular.Weak.Flight`](../Boltzmann/Angular/Weak/Flight.lean) — Pair integration on the open slab.
- [`Boltzmann.Angular.Weak.Cost`](../Boltzmann/Angular/Weak/Cost.lean) — The sharp angular cost for compactly supported test functions.
- [`Boltzmann.Angular.Weak.Incoming`](../Boltzmann/Angular/Weak/Incoming.lean) — Absolute pair bounds and convergence of the angular restriction.
- [`Boltzmann.Angular.Weak.Slab`](../Boltzmann/Angular/Weak/Slab.lean) — The symmetric weak integral on spacetime.
- [`Boltzmann.Angular.Weak.Truncation`](../Boltzmann/Angular/Weak/Truncation.lean) — Testing the scattering limit at ordinary times.
- [`Boltzmann.Angular.Weak.Exchange`](../Boltzmann/Angular/Weak/Exchange.lean) — Pre-postcollisional exchange and passage to the angular limit.
- [`Boltzmann.Angular.Weak.Main`](../Boltzmann/Angular/Weak/Main.lean) — Agreement with the symmetric weak formulation.

### Distributional solutions, moments and phase Sobolev spaces

- [`Boltzmann.Data.Weak`](../Boltzmann/Data/Weak.lean) — Distributional equation on the open slab.
- [`Boltzmann.Data.SobolevWeight`](../Boltzmann/Data/SobolevWeight.lean) — An integrable Fourier majorant for every Sobolev order.
- [`Boltzmann.Data.Transport`](../Boltzmann/Data/Transport.lean) — Uniform integrability of the transported weights.
- [`Boltzmann.Data.Line`](../Boltzmann/Data/Line.lean) — Integration by parts on each characteristic.
- [`Boltzmann.Data.Moments`](../Boltzmann/Data/Moments.lean) — Phase moments and density bounds.
- [`Boltzmann.Data.Distribution`](../Boltzmann/Data/Distribution.lean) — The characteristic identity implies the distributional equation.
- [`Boltzmann.Data.Conservation`](../Boltzmann/Data/Conservation.lean) — Passing conservation laws through the approximation.
- [`Boltzmann.Data.Entropy`](../Boltzmann/Data/Entropy.lean) — Absolute entropy and the spatial second moment.
- [`Boltzmann.Data.Fourier`](../Boltzmann/Data/Fourier.lean) — Quantitative phase Fourier decay.
- [`Boltzmann.Data.Spacetime`](../Boltzmann/Data/Spacetime.lean) — Integrability in spacetime from the characteristic estimates.
- [`Boltzmann.Data.Hilbert`](../Boltzmann/Data/Hilbert.lean) — Hilbert space realisation of the phase Sobolev norm.
- [`Boltzmann.Data.SobolevSlice`](../Boltzmann/Data/SobolevSlice.lean) — Sobolev bounds for a single time slice.
- [`Boltzmann.Data.Limit`](../Boltzmann/Data/Limit.lean) — Removing the regularisation along characteristics.
- [`Boltzmann.Data.Sobolev`](../Boltzmann/Data/Sobolev.lean) — Continuity in every phase Sobolev space.
- [`Boltzmann.Data.Rapid`](../Boltzmann/Data/Rapid.lean) — Rapid phase decay from moment propagation.
- [`Boltzmann.Data.Consequences`](../Boltzmann/Data/Consequences.lean) — Consequences of the diagonal compactness theorem.
- [`Boltzmann.Data.Conclusions`](../Boltzmann/Data/Conclusions.lean) — Integral clauses of the main theorem.
- [`Boltzmann.Data.Strong`](../Boltzmann/Data/Strong.lean) — Strong convergence on the slab.
- [`Boltzmann.Data.Approximants`](../Boltzmann/Data/Approximants.lean) — Integral estimates for the entire regularising family.

### Moment inequalities and conservation

- [`Boltzmann.Data.Povzner.RealPower`](../Boltzmann/Data/Povzner/RealPower.lean) — Tangent bounds for the real powers in §5.
- [`Boltzmann.Data.Povzner.Algebra`](../Boltzmann/Data/Povzner/Algebra.lean) — Polynomial estimates for Povzner's argument.
- [`Boltzmann.Data.Povzner.Mixing`](../Boltzmann/Data/Povzner/Mixing.lean) — An algebraic form of the angular sign.
- [`Boltzmann.Data.Povzner.Jump`](../Boltzmann/Data/Povzner/Jump.lean) — The pair increment for moments.
- [`Boltzmann.Data.Povzner.RealMixing`](../Boltzmann/Data/Povzner/RealMixing.lean) — Mixing of a pair with real moment order.
- [`Boltzmann.Data.Povzner.Gronwall`](../Boltzmann/Data/Povzner/Gronwall.lean) — Integral Gronwall estimate through the focus.
- [`Boltzmann.Data.Povzner.Gauge`](../Boltzmann/Data/Povzner/Gauge.lean) — Transported brackets under the collision map.
- [`Boltzmann.Data.Povzner.Azimuth`](../Boltzmann/Data/Povzner/Azimuth.lean) — Azimuthal averaging in the moment argument.
- [`Boltzmann.Data.Povzner.Frequency`](../Boltzmann/Data/Povzner/Frequency.lean) — Collision frequencies for the moment argument.
- [`Boltzmann.Data.Povzner.Estimate`](../Boltzmann/Data/Povzner/Estimate.lean) — A uniform Povzner inequality.
- [`Boltzmann.Data.Povzner.RealAzimuth`](../Boltzmann/Data/Povzner/RealAzimuth.lean) — Azimuthal estimate at arbitrary real order.
- [`Boltzmann.Data.Povzner.Time`](../Boltzmann/Data/Povzner/Time.lean) — Integrable time coefficient in the moment bound.
- [`Boltzmann.Data.Povzner.Truncation`](../Boltzmann/Data/Povzner/Truncation.lean) — Bounded tests for the moment argument.
- [`Boltzmann.Data.Povzner.RealEstimate`](../Boltzmann/Data/Povzner/RealEstimate.lean) — The angular Povzner estimate for every real b > 2.
- [`Boltzmann.Data.Povzner.Invariant`](../Boltzmann/Data/Povzner/Invariant.lean) — Bounded approximations of the collision invariants.
- [`Boltzmann.Data.Povzner.Mode`](../Boltzmann/Data/Povzner/Mode.lean) — Transported observables.
- [`Boltzmann.Data.Povzner.Pair`](../Boltzmann/Data/Povzner/Pair.lean) — Integrating the symmetric pair estimate.
- [`Boltzmann.Data.Povzner.Balance`](../Boltzmann/Data/Povzner/Balance.lean) — Balance law for a bounded transported observable.
- [`Boltzmann.Data.Povzner.Slice`](../Boltzmann/Data/Povzner/Slice.lean) — Applying the bounded weak identity on a time slice.
- [`Boltzmann.Data.Povzner.CappedPair`](../Boltzmann/Data/Povzner/CappedPair.lean) — Testing the regularised operator and removing the test cutoff.
- [`Boltzmann.Data.Povzner.Fatou`](../Boltzmann/Data/Povzner/Fatou.lean) — Passage to nonnegative moments by Fatou's lemma.
- [`Boltzmann.Data.Povzner.UniformPair`](../Boltzmann/Data/Povzner/UniformPair.lean) — Uniform growth rate of spatial and velocity moments.
- [`Boltzmann.Data.Povzner.Regularised`](../Boltzmann/Data/Povzner/Regularised.lean) — Testing with arbitrary even powers at a fixed regularisation.
- [`Boltzmann.Data.Povzner.Uniform`](../Boltzmann/Data/Povzner/Uniform.lean) — Moment propagation independent of regularisation.
- [`Boltzmann.Data.Povzner.Initial`](../Boltzmann/Data/Povzner/Initial.lean) — Initial moments and the explicit propagation bound.
- [`Boltzmann.Data.Povzner.Limit`](../Boltzmann/Data/Povzner/Limit.lean) — Arbitrary moments of the limiting solution.
- [`Boltzmann.Data.Povzner.Conservation`](../Boltzmann/Data/Povzner/Conservation.lean) — Conservation of mass, momentum and kinetic energy.
- [`Boltzmann.Data.Povzner.Construction`](../Boltzmann/Data/Povzner/Construction.lean) — Moment hypotheses from the actual construction.

### From integrated moments to pointwise decay

- [`Boltzmann.Data.Rapid.Ball`](../Boltzmann/Data/Rapid/Ball.lean) — From transported moments to pointwise decay.
- [`Boltzmann.Data.Rapid.Interpolation`](../Boltzmann/Data/Rapid/Interpolation.lean) — Interpolating the rapid decay of phase derivatives.

### Positivity off the focus

- [`Boltzmann.Angular.Spread`](../Boltzmann/Angular/Spread.lean) — Geometry of Carleman's positivity argument.
- [`Boltzmann.Angular.Gradient`](../Boltzmann/Angular/Gradient.lean) — Phase regularity of the slow term.
- [`Boltzmann.Angular.Gain`](../Boltzmann/Angular/Gain.lean) — Strictly positive gain at a hypothetical zero.
- [`Boltzmann.Angular.Positivity`](../Boltzmann/Angular/Positivity.lean) — Strict positivity away from the focusing time.
- [`Boltzmann.Angular.Reversal`](../Boltzmann/Angular/Reversal.lean) — The term with all derivatives in the first slot.

### Time differentiation and mixed regularity

- [`Boltzmann.Fast.Flow`](../Boltzmann/Fast/Flow.lean) — Similarities generated by the commuting fields.
- [`Boltzmann.Fast.Measurability`](../Boltzmann/Fast/Measurability.lean) — Measurability for velocity integration.
- [`Boltzmann.Fast.Weights`](../Boltzmann/Fast/Weights.lean) — Weights for integrating the fast tail.
- [`Boltzmann.Fast.Similarity`](../Boltzmann/Fast/Similarity.lean) — Decay estimates under similarity transformations.
- [`Boltzmann.Fast.Transport`](../Boltzmann/Fast/Transport.lean) — Time derivatives of the transport equation.
- [`Boltzmann.Fast.Kernel`](../Boltzmann/Fast/Kernel.lean) — An integrable kernel for time orders strictly below k.
- [`Boltzmann.Fast.Coordinates`](../Boltzmann/Fast/Coordinates.lean) — Reconstructing the phase and joint derivatives.
- [`Boltzmann.Fast.Input`](../Boltzmann/Fast/Input.lean) — Incoming profiles and estimates for the two factors.
- [`Boltzmann.Fast.Parametric`](../Boltzmann/Fast/Parametric.lean) — Continuity and first derivatives under the limiting integral.
- [`Boltzmann.Fast.Jets`](../Boltzmann/Fast/Jets.lean) — Phase derivatives on tuples of coordinate vectors.
- [`Boltzmann.Fast.Decay`](../Boltzmann/Fast/Decay.lean) — Locally uniform velocity decay.
- [`Boltzmann.Fast.JetAlgebra`](../Boltzmann/Fast/JetAlgebra.lean) — Phase regularity under algebraic operations.
- [`Boltzmann.Fast.Pair`](../Boltzmann/Fast/Pair.lean) — Joint regularity and translation derivatives of the collision operator.
- [`Boltzmann.Fast.Time`](../Boltzmann/Fast/Time.lean) — Time derivatives across the focusing time.
- [`Boltzmann.Fast.WordAlgebra`](../Boltzmann/Fast/WordAlgebra.lean) — Uniform envelopes for transport words.
- [`Boltzmann.Fast.RapidAngular`](../Boltzmann/Fast/RapidAngular.lean) — Rapid decay of the averaged angular term.
- [`Boltzmann.Fast.Slide`](../Boltzmann/Fast/Slide.lean) — Separating transport from the time derivative.
- [`Boltzmann.Fast.Control`](../Boltzmann/Fast/Control.lean) — The velocity weight at a fixed time order.
- [`Boltzmann.Fast.RapidPair`](../Boltzmann/Fast/RapidPair.lean) — Rapid velocity decay under the collision operator.
- [`Boltzmann.Fast.Evolution`](../Boltzmann/Fast/Evolution.lean) — The differentiated equation through time one.
- [`Boltzmann.Fast.Commute`](../Boltzmann/Fast/Commute.lean) — Commuting transport fields with the limiting collision operator.
- [`Boltzmann.Fast.Joint`](../Boltzmann/Fast/Joint.lean) — Joint smoothness from the time recurrence.
- [`Boltzmann.Fast.WordPair`](../Boltzmann/Fast/WordPair.lean) — The commuted collision estimate at integrable time orders.
- [`Boltzmann.Fast.JointOn`](../Boltzmann/Fast/JointOn.lean) — Partial derivatives of smooth profiles on a closed slab.
- [`Boltzmann.Fast.Smooth`](../Boltzmann/Fast/Smooth.lean) — Smoothness off the focus and for the truncated problem.
- [`Boltzmann.Fast.Regularity`](../Boltzmann/Fast/Regularity.lean) — The uniform mixed-derivative estimate.
- [`Boltzmann.Fast.Classical`](../Boltzmann/Fast/Classical.lean) — The classical scattering equation for the Schwartz approximants.

## §6 · Uniqueness and Schwartz data

### Weighted comparison on initial intervals

- [`Boltzmann.Uniqueness.Frame`](../Boltzmann/Uniqueness/Frame.lean) — Resolving pure velocity directions in the transport fields.
- [`Boltzmann.Uniqueness.Velocity`](../Boltzmann/Uniqueness/Velocity.lean) — Recovering a velocity jet from transport words.
- [`Boltzmann.Uniqueness.Hessian`](../Boltzmann/Uniqueness/Hessian.lean) — Weighted velocity derivatives on the small-jump ball.
- [`Boltzmann.Uniqueness.Contact`](../Boltzmann/Uniqueness/Contact.lean) — Attainment of a first contact in unbounded phase space.
- [`Boltzmann.Uniqueness.Comparison`](../Boltzmann/Uniqueness/Comparison.lean) — A comparison principle for §6.
- [`Boltzmann.Uniqueness.Profiles`](../Boltzmann/Uniqueness/Profiles.lean) — Velocity estimates for the two comparison terms.
- [`Boltzmann.Uniqueness.Sign`](../Boltzmann/Uniqueness/Sign.lean) — The comparison inequality in scattering variables.
- [`Boltzmann.Uniqueness.Source`](../Boltzmann/Uniqueness/Source.lean) — Source estimate at comparison times in §6.
- [`Boltzmann.Uniqueness.Transport`](../Boltzmann/Uniqueness/Transport.lean) — Transport of a signed difference in §6.
- [`Boltzmann.Uniqueness.Bilinear`](../Boltzmann/Uniqueness/Bilinear.lean) — General weighted bilinear estimate.
- [`Boltzmann.Uniqueness.Exclusion`](../Boltzmann/Uniqueness/Exclusion.lean) — Excluding first contacts for both angular laws.
- [`Boltzmann.Uniqueness.Line`](../Boltzmann/Uniqueness/Line.lean) — Time integrals of the comparison weight.
- [`Boltzmann.Uniqueness.Criterion`](../Boltzmann/Uniqueness/Criterion.lean) — The uniqueness criterion.
- [`Boltzmann.Uniqueness.Power`](../Boltzmann/Uniqueness/Power.lean) — Applying the bilinear and geometric estimates to §6.
- [`Boltzmann.Uniqueness.Original`](../Boltzmann/Uniqueness/Original.lean) — The original scattering equation for competitors.
- [`Boltzmann.Uniqueness.Main`](../Boltzmann/Uniqueness/Main.lean) — Uniqueness on every initial interval.

### Truncation, rapid decay and Schwartz maps

- [`Boltzmann.Data.CutoffError`](../Boltzmann/Data/CutoffError.lean) — Quantitative approximation of the tilted Gaussian.
- [`Boltzmann.Data.CutoffNorm`](../Boltzmann/Data/CutoffNorm.lean) — Convergence of the Schwartz data in every phase Sobolev norm.
- [`Boltzmann.Data.Schwartz`](../Boltzmann/Data/Schwartz.lean) — Rapid decay in the full phase space.
- [`Boltzmann.Data.SchwartzJets`](../Boltzmann/Data/SchwartzJets.lean) — Uniform phase decay in separate variables.
- [`Boltzmann.Data.Truncated`](../Boltzmann/Data/Truncated.lean) — Schwartz maps for the truncated data.
- [`Boltzmann.Data.SchwartzAlgebra`](../Boltzmann/Data/SchwartzAlgebra.lean) — The transport drift preserves phase decay.
- [`Boltzmann.Data.SchwartzEvolution`](../Boltzmann/Data/SchwartzEvolution.lean) — All time derivatives of a Schwartz solution.
- [`Boltzmann.Data.SchwartzCorollary`](../Boltzmann/Data/SchwartzCorollary.lean) — The diagonal sequence of smooth solutions.

## Assembly and verification

### One family with the simultaneous conclusions

- [`Boltzmann.Theorem.Focus`](../Boltzmann/Theorem/Focus.lean) — The classical equation through the focus.
- [`Boltzmann.Theorem.Family`](../Boltzmann/Theorem/Family.lean) — Solutions and their estimates from the uniform construction.
- [`Boltzmann.Theorem.Profiles`](../Boltzmann/Theorem/Profiles.lean) — A common construction for Theorem 1 and the Schwartz corollary.
- [`Boltzmann.Theorem.Original`](../Boltzmann/Theorem/Original.lean) — From the uniform estimates to Theorem 1 and uniqueness.
- [`Boltzmann.Theorem.Truncated`](../Boltzmann/Theorem/Truncated.lean) — Approximation by smooth rapidly decreasing solutions.

### Headline theorems and axiom report

- [`Boltzmann.AxiomAudit`](../Boltzmann/AxiomAudit.lean) — Public axiom audit for Theorem 1 and §6.
- [`Boltzmann.MainTheorem`](../Boltzmann/MainTheorem.lean) — Theorem 1 and the results of §6.

### Physical-angle statement and transfer theorems

- [`Boltzmann.ChallengeStatement.Statement`](../Boltzmann/ChallengeStatement/Statement.lean) — Finite-time blow-up of time derivatives for the Boltzmann equation by kinetic focusing.
- [`Boltzmann.ChallengeStatement.Angle`](../Boltzmann/ChallengeStatement/Angle.lean) — Returning to the original polar angle.
- [`Boltzmann.ChallengeStatement.Original`](../Boltzmann/ChallengeStatement/Original.lean) — Theorem 1 and uniqueness in the original scattering variables.
- [`Boltzmann.ChallengeStatement.Schwartz`](../Boltzmann/ChallengeStatement/Schwartz.lean) — The Schwartz corollary in the original scattering variables.
- [`Boltzmann.ChallengeStatement.Main`](../Boltzmann/ChallengeStatement/Main.lean) — Theorem 1 for angular densities given up to null sets.
- [`Boltzmann.ChallengeStatement.Competitors`](../Boltzmann/ChallengeStatement/Competitors.lean) — Competitors in the physical scattering variables.
- [`Boltzmann.ChallengeStatement.Intervals`](../Boltzmann/ChallengeStatement/Intervals.lean) — Uniqueness on any initial subinterval.

### The signed collision integral on the full sphere

- [`Boltzmann.Spherical.Kernel`](../Boltzmann/Spherical/Kernel.lean) — The signed product integral over partner velocities and the outgoing sphere.
- [`Boltzmann.Spherical.Folding`](../Boltzmann/Spherical/Folding.lean) — Folding after symmetric deletion of the two polar caps.
- [`Boltzmann.Spherical.Signed`](../Boltzmann/Spherical/Signed.lean) — Equality of the angular integrals for continuous even tests.
- [`Boltzmann.Spherical.Measure`](../Boltzmann/Spherical/Measure.lean) — Finiteness of the polar measure at the required truncations.
- [`Boltzmann.Spherical.Absolute`](../Boltzmann/Spherical/Absolute.lean) — Equivalence of the two absolute integrability conditions.
- [`Boltzmann.Spherical.Value`](../Boltzmann/Spherical/Value.lean) — The signed collision integral at finite truncations and in the limit.
- [`Boltzmann.Spherical.Statement`](../Boltzmann/Spherical/Statement.lean) — Solutions, competitors and Schwartz approximations in sphere variables.
- [`Boltzmann.Spherical.Equivalence`](../Boltzmann/Spherical/Equivalence.lean) — Transfer of the solution and both family statements in either direction.
- [`Boltzmann.Spherical.Main`](../Boltzmann/Spherical/Main.lean) — Theorem 1 and §6 for a given differential cross section.
- [`Boltzmann.Spherical.Lift`](../Boltzmann/Spherical/Lift.lean) — An even measurable cross section for any admissible polar law.
- [`Boltzmann.Spherical.Realisation`](../Boltzmann/Spherical/Realisation.lean) — Simultaneous conclusions on the sphere for densities given up to null sets.
- [`Boltzmann.Spherical.HardSpheres`](../Boltzmann/Spherical/HardSpheres.lean) — The untruncated hard sphere integral with the factor one half.
- [`Boltzmann.Spherical.Example`](../Boltzmann/Spherical/Example.lean) — The hard sphere equation through the focus and logarithmic divergence at order three.

### Top-level files

- [`Solution.lean`](../Solution.lean) proves the independent theorem in scattering coordinates.
- [`Challenge.lean`](../Challenge.lean) supplies the standalone comparator input with one intentional hole.
- [`Check.lean`](../Check.lean) prints the types of selected results.
- [`CheckDecls.lean`](../CheckDecls.lean) checks referenced names and inspects compiled project constants.
