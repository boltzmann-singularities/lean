# Landau module map

## Entry points

The [standalone statement](../Challenge.lean) imports only Mathlib.
Its [proof](../Solution.lean) applies the library translation of the quantitative result.
[Landau.lean](../Landau.lean) collects the library modules.

| Result | Statement or structure | Proof |
| --- | --- | --- |
| Standalone problem | [`LandauChallenge.KineticFocusing`](../Challenge.lean#L219) | [`LandauChallenge.kinetic_focusing`](../Landau/ChallengeStatement/Main.lean#L133) |
| Remark 2 | [`LandauChallenge.ExponentTwo`](../Challenge.lean#L240) | [`LandauChallenge.exponent_two`](../Landau/ChallengeStatement/Main.lean#L139) |
| Endpoint sharpness | [`LandauChallenge.Sharpness`](../Challenge.lean#L246) | [`LandauChallenge.sharpness`](../Landau/ChallengeStatement/Main.lean#L149) |
| Theorem 1 | [`Landau.KineticFocusing`](../Landau/Main.lean#L68) | [`Landau.kinetic_focusing_holds`](../Landau/MainTheorem.lean#L88) |
| Moving solution | [`Landau.Controlled`](../Landau/Construction/Estimates.lean#L34) | [`Landau.exists_controlled`](../Landau/Construction/Existence.lean#L25) |
| Physical solution | [`Landau.FocusingSolution`](../Landau/Main.lean#L28) | [`Landau.kinetic_focusing`](../Landau/MainTheorem.lean#L68) |
| Further conclusions | [`Landau.FurtherConclusions`](../Landau/Consequences.lean#L27) | [`Landau.kinetic_focusing_full`](../Landau/Consequences.lean#L57) |
| Explicit bounds | [`Landau.QuantitativeFocusing`](../Landau/Bundled.lean#L48) | [`Landau.kinetic_focusing_with_bounds`](../Landau/Bundled.lean#L141) |

## Proof routes

Each arrow follows a direct import. Select a module to see its source and neighbours.

- **Delayed evolution** · [Construction.Existence](#mod-construction-existence) → [Approximation.Steps](#mod-approximation-steps) → [Approximation.Slab](#mod-approximation-slab) → [Approximation.Columns](#mod-approximation-columns) → [Linear.Forced](#mod-linear-forced) → [Galerkin.Main](#mod-galerkin-main)
- **Uniform estimates** · [Construction.Existence](#mod-construction-existence) → [Bernstein.Bootstrap](#mod-bernstein-bootstrap) → [Bernstein.Higher](#mod-bernstein-higher) → [Bernstein.Comparison](#mod-bernstein-comparison) → [Bernstein.Input](#mod-bernstein-input)
- **Nonlinear limit** · [MainTheorem](#mod-maintheorem) → [Construction.Existence](#mod-construction-existence) → [Limit.Equation](#mod-limit-equation) → [Limit.Collision](#mod-limit-collision)
- **Conservation** · [MainTheorem](#mod-maintheorem) → [Conservation.Main](#mod-conservation-main) → [Conservation.Time](#mod-conservation-time) → [Conservation.Local](#mod-conservation-local)
- **Hydrodynamic limits** · [Main](#mod-main) → [Construction.Classical](#mod-construction-classical) → [Construction.Equation](#mod-construction-equation) → [Hydro.Main](#mod-hydro-main)
- **Uniqueness** · [MainTheorem](#mod-maintheorem) → [Focusing.Main](#mod-focusing-main) → [Uniqueness.Main](#mod-uniqueness-main) → [Uniqueness.Comparison](#mod-uniqueness-comparison)
- **Terminal trace** · [Focusing.Main](#mod-focusing-main) → [Focusing.Cusp](#mod-focusing-cusp) → [Data.Trace](#mod-data-trace) → [Data.TraceC1](#mod-data-tracec1) → [Data.FocusTrace](#mod-data-focustrace)
- **Time singularity** · [Focusing.Scale](#mod-focusing-scale) → [Singularity.Consequences](#mod-singularity-consequences) → [Singularity.TimeLaw](#mod-singularity-timelaw) → [Singularity.Curvature](#mod-singularity-curvature)
- **Hessian asymptotics** · [Focusing.Main](#mod-focusing-main) → [Singularity.MixedLimit](#mod-singularity-mixedlimit) → [Singularity.ProductLimits](#mod-singularity-productlimits) → [Singularity.Translation](#mod-singularity-translation)
- **Quantitative bounds** · [Bundled](#mod-bundled) → [Numeric.Dissipation](#mod-numeric-dissipation) → [Numeric.Main](#mod-numeric-main) → [Consequences](#mod-consequences) → [MainTheorem](#mod-maintheorem)
- **Separate Euler construction** · [Linear.Existence](#mod-linear-existence) → [Linear.Residual](#mod-linear-residual) → [Linear.Regularity](#mod-linear-regularity) → [Linear.Derivative](#mod-linear-derivative) → [Linear.Compactness](#mod-linear-compactness)

## Groups

The 363 modules under [Landau/](../Landau/) are grouped by directory.
The first column in each group opens the Lean source. The final two columns
link to direct imports and importers within the library. Links within a group
omit the common directory prefix.

| Group | Modules | Subject |
| --- | ---: | --- |
| [Top level](#top-level) | 7 | Profile, operators, theorem statements and proofs |
| [Approximation](#approximation) | 4 | Delayed equation and method of steps |
| [Bernstein](#bernstein) | 22 | Maximum principle, commutators and uniform derivative estimates |
| [ChallengeStatement](#challengestatement) | 2 | — |
| [Coefficient](#coefficient) | 10 | Differentiation and bounds for the cutoff and uncut matrices |
| [Conservation](#conservation) | 40 | Collision invariants, divergence form, local laws and global conservation |
| [Construction](#construction) | 7 | Moving coordinates, physical equation and nonlinear existence |
| [Data](#data) | 33 | Analytic initial data, weighted estimates, entropy and the trace |
| [Diffusion](#diffusion) | 9 | Coulomb matrix, positivity and differentiability |
| [Exterior](#exterior) | 3 | Hydrodynamic limits away from the focus |
| [Focusing](#focusing) | 8 | Time singularity, spatial Hessian and cusp |
| [Galerkin](#galerkin) | 39 | Fourier projections, energy estimates and linear existence |
| [Hydro](#hydro) | 16 | Focusing scales, velocity moments and limiting fields |
| [Joint](#joint) | 11 | Joint space and time smoothness through the initial time |
| [Kernel](#kernel) | 12 | Scalar Coulomb potentials and localisation estimates |
| [Limit](#limit) | 10 | Compactness and convergence of the delayed approximations |
| [Linear](#linear) | 20 | Time slabs, forced evolution and the separate symmetric Euler construction |
| [Maxwellian](#maxwellian) | 4 | Local Maxwellian example and collision cancellation |
| [Numeric](#numeric) | 26 | Explicit amplitude threshold and constants |
| [Sharp](#sharp) | 4 | Matching upper and lower bounds for the derivative norms |
| [Singularity](#singularity) | 41 | Curvature, leading asymptotics and trace regularity |
| [Sobolev](#sobolev) | 10 | Fourier H², bounded derivatives and continuous trajectories |
| [Threshold](#threshold) | 16 | Critical exponent for the free collision integral |
| [Uniqueness](#uniqueness) | 9 | Comparison and rotation invariance |

### Top level

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-basic"></a>[`Basic`](../Landau/Basic.lean) | Order and continuity of the profile | [Conventions](#mod-conventions) | [Bernstein.Words](#mod-bernstein-words), [Conservation.Invariant](#mod-conservation-invariant), [Construction.Delay](#mod-construction-delay), [Data.Analytic](#mod-data-analytic), [Data.Dyadic](#mod-data-dyadic), [Data.Localisation](#mod-data-localisation), [Hydro.Profile](#mod-hydro-profile), [Hydro.Scale](#mod-hydro-scale), [Kernel.Radial](#mod-kernel-radial) |
| <a name="mod-bundled"></a>[`Bundled`](../Landau/Bundled.lean) | The same solution in the three normed spaces | [Conservation.LocalLimit](#mod-conservation-locallimit), [Numeric.Dissipation](#mod-numeric-dissipation), [Numeric.Streaming](#mod-numeric-streaming), [Singularity.TraceExpansions](#mod-singularity-traceexpansions), [Sobolev.Extension](#mod-sobolev-extension), [Sobolev.Main](#mod-sobolev-main) | [ChallengeStatement.Main](#mod-challengestatement-main) |
| <a name="mod-consequences"></a>[`Consequences`](../Landau/Consequences.lean) | Further conclusions of kinetic focusing | [MainTheorem](#mod-maintheorem), [Exterior.Main](#mod-exterior-main), [Sharp.Main](#mod-sharp-main), [Data.EntropyIdentity](#mod-data-entropyidentity) | [Numeric.Main](#mod-numeric-main) |
| <a name="mod-conventions"></a>[`Conventions`](../Landau/Conventions.lean) | The Landau–Coulomb focusing profile | — | [Basic](#mod-basic), [Bernstein.Barrier](#mod-bernstein-barrier), [Conservation.Statement](#mod-conservation-statement), [Data.Shear](#mod-data-shear), [Data.Statements](#mod-data-statements), [Hydro.Fields](#mod-hydro-fields), [Kernel.Conventions](#mod-kernel-conventions), [Kernel.Log](#mod-kernel-log), [Linear.Definitions](#mod-linear-definitions), [Operators](#mod-operators), [Singularity.RadialConstant](#mod-singularity-radialconstant), [Singularity.Statement](#mod-singularity-statement), [Threshold.Inversion](#mod-threshold-inversion), [Threshold.Radial](#mod-threshold-radial) |
| <a name="mod-main"></a>[`Main`](../Landau/Main.lean) | Kinetic focusing, Theorem 1 | [Construction.Classical](#mod-construction-classical), [Conservation.Statement](#mod-conservation-statement), [Data.Statements](#mod-data-statements), [Singularity.Statement](#mod-singularity-statement) | [Hydro.Incoming](#mod-hydro-incoming), [MainTheorem](#mod-maintheorem) |
| <a name="mod-maintheorem"></a>[`MainTheorem`](../Landau/MainTheorem.lean) | Proof of Theorem 1 | [Main](#mod-main), [Construction.Existence](#mod-construction-existence), [Conservation.Main](#mod-conservation-main), [Data.Entropy](#mod-data-entropy), [Focusing.Main](#mod-focusing-main), [Joint.Smooth](#mod-joint-smooth) | [Consequences](#mod-consequences) |
| <a name="mod-operators"></a>[`Operators`](../Landau/Operators.lean) | Coulomb diffusion and derivatives in moving coordinates | [Conventions](#mod-conventions) | [Approximation.Cholesky](#mod-approximation-cholesky), [Bernstein.Words](#mod-bernstein-words), [Data.Euler](#mod-data-euler), [Diffusion.Geometry](#mod-diffusion-geometry) |

[Back to groups](#groups)

### Approximation

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-approximation-cholesky"></a>[`Cholesky`](../Landau/Approximation/Cholesky.lean) | Smooth factorisation of the diffusion matrix | [Linear.Calculus](#mod-linear-calculus), [Landau.Operators](#mod-operators) | [Columns](#mod-approximation-columns) |
| <a name="mod-approximation-columns"></a>[`Columns`](../Landau/Approximation/Columns.lean) | Columns and source term of a delayed step | [Cholesky](#mod-approximation-cholesky), [Construction.Delay](#mod-construction-delay), [Linear.Forced](#mod-linear-forced) | [Slab](#mod-approximation-slab) |
| <a name="mod-approximation-slab"></a>[`Slab`](../Landau/Approximation/Slab.lean) | A single delayed step | [Columns](#mod-approximation-columns), [Diffusion.Slab](#mod-diffusion-slab), [Linear.Slab](#mod-linear-slab) | [Steps](#mod-approximation-steps) |
| <a name="mod-approximation-steps"></a>[`Steps`](../Landau/Approximation/Steps.lean) | Existence of the delayed approximations | [Slab](#mod-approximation-slab) | [Construction.Existence](#mod-construction-existence), [Numeric.Higher](#mod-numeric-higher) |

[Back to groups](#groups)

### Bernstein

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-bernstein-barrier"></a>[`Barrier`](../Landau/Bernstein/Barrier.lean) | The logarithmic Bernstein barrier | [Maximum](#mod-bernstein-maximum), [Landau.Conventions](#mod-conventions) | [Time](#mod-bernstein-time) |
| <a name="mod-bernstein-bootstrap"></a>[`Bootstrap`](../Landau/Bernstein/Bootstrap.lean) | Uniform estimates for the delayed approximations | [Higher](#mod-bernstein-higher), [Uniform](#mod-bernstein-uniform) | [Construction.Existence](#mod-construction-existence), [Numeric.Higher](#mod-numeric-higher) |
| <a name="mod-bernstein-bounds"></a>[`Bounds`](../Landau/Bernstein/Bounds.lean) | Bounds for one time slice of the commuted equation | [Time](#mod-bernstein-time), [Data.Weights](#mod-data-weights) | [Contraction](#mod-bernstein-contraction) |
| <a name="mod-bernstein-comparison"></a>[`Comparison`](../Landau/Bernstein/Comparison.lean) | Closing the low-order bootstrap | [Input](#mod-bernstein-input) | [Higher](#mod-bernstein-higher), [Numeric.Peak](#mod-numeric-peak) |
| <a name="mod-bernstein-contraction"></a>[`Contraction`](../Landau/Bernstein/Contraction.lean) | The cost of the velocity Hessian | [Bounds](#mod-bernstein-bounds), [Leibniz](#mod-bernstein-leibniz) | [Reaction](#mod-bernstein-reaction), [Conservation.Physical](#mod-conservation-physical), [Numeric.Profile](#mod-numeric-profile), [Singularity.FineRhs](#mod-singularity-finerhs), [Uniqueness.Hessian](#mod-uniqueness-hessian) |
| <a name="mod-bernstein-diffusion"></a>[`Diffusion`](../Landau/Bernstein/Diffusion.lean) | Diffusion at a spatial maximum and the product rule | [Maximum](#mod-bernstein-maximum), [Diffusion.Geometry](#mod-diffusion-geometry) | [Energy](#mod-bernstein-energy), [Singularity.ProductLimits](#mod-singularity-productlimits) |
| <a name="mod-bernstein-dissipation"></a>[`Dissipation`](../Landau/Bernstein/Dissipation.lean) | Absorbing the commutator gradients | [Energy](#mod-bernstein-energy) | [Drift](#mod-bernstein-drift) |
| <a name="mod-bernstein-drift"></a>[`Drift`](../Landau/Bernstein/Drift.lean) | Commuting the principal diffusion through the weight | [Operator](#mod-bernstein-operator), [Dissipation](#mod-bernstein-dissipation) | [OneHit](#mod-bernstein-onehit) |
| <a name="mod-bernstein-energy"></a>[`Energy`](../Landau/Bernstein/Energy.lean) | Normalised derivatives and Bernstein energy | [Diffusion](#mod-bernstein-diffusion), [Words](#mod-bernstein-words), [Data.Analytic](#mod-data-analytic), [Construction.Estimates](#mod-construction-estimates) | [Dissipation](#mod-bernstein-dissipation), [Time](#mod-bernstein-time), [Galerkin.Basic](#mod-galerkin-basic), [Galerkin.FieldBounds](#mod-galerkin-fieldbounds) |
| <a name="mod-bernstein-higher"></a>[`Higher`](../Landau/Bernstein/Higher.lean) | The higher-order induction and differentiated right-hand side | [Comparison](#mod-bernstein-comparison) | [Bootstrap](#mod-bernstein-bootstrap), [Running](#mod-bernstein-running) |
| <a name="mod-bernstein-input"></a>[`Input`](../Landau/Bernstein/Input.lean) | The inputs to the Bernstein estimates on a delayed slab | [Residual](#mod-bernstein-residual), [Coefficient.Bounds](#mod-coefficient-bounds), [Diffusion.CS](#mod-diffusion-cs) | [Comparison](#mod-bernstein-comparison) |
| <a name="mod-bernstein-leibniz"></a>[`Leibniz`](../Landau/Bernstein/Leibniz.lean) | Leibniz rule for commutation with the diffusion matrix | [Words](#mod-bernstein-words) | [Contraction](#mod-bernstein-contraction), [Diffusion.Slab](#mod-diffusion-slab), [Galerkin.FieldBounds](#mod-galerkin-fieldbounds), [Galerkin.Parts](#mod-galerkin-parts), [Joint.Spatial](#mod-joint-spatial) |
| <a name="mod-bernstein-maximum"></a>[`Maximum`](../Landau/Bernstein/Maximum.lean) | First contact and the parabolic maximum principle | — | [Barrier](#mod-bernstein-barrier), [Diffusion](#mod-bernstein-diffusion), [Linear.Forced](#mod-linear-forced) |
| <a name="mod-bernstein-onehit"></a>[`OneHit`](../Landau/Bernstein/OneHit.lean) | The commutator with one derivative on the coefficient | [Drift](#mod-bernstein-drift) | [Residual](#mod-bernstein-residual) |
| <a name="mod-bernstein-operator"></a>[`Operator`](../Landau/Bernstein/Operator.lean) | The matrix commutator and the sharp right-hand side estimate | [Reaction](#mod-bernstein-reaction) | [Drift](#mod-bernstein-drift), [Galerkin.Hits](#mod-galerkin-hits), [Limit.Algebra](#mod-limit-algebra) |
| <a name="mod-bernstein-reaction"></a>[`Reaction`](../Landau/Bernstein/Reaction.lean) | The differentiated reaction term | [Contraction](#mod-bernstein-contraction) | [Operator](#mod-bernstein-operator) |
| <a name="mod-bernstein-residual"></a>[`Residual`](../Landau/Bernstein/Residual.lean) | The normalised equation and Bernstein inequality | [OneHit](#mod-bernstein-onehit) | [Input](#mod-bernstein-input) |
| <a name="mod-bernstein-running"></a>[`Running`](../Landau/Bernstein/Running.lean) | The running energy inequality in §3.3 | [Higher](#mod-bernstein-higher) | — |
| <a name="mod-bernstein-time"></a>[`Time`](../Landau/Bernstein/Time.lean) | Time derivatives of the normalised words | [Barrier](#mod-bernstein-barrier), [Energy](#mod-bernstein-energy), [Construction.Delay](#mod-construction-delay), [Linear.Mixed](#mod-linear-mixed) | [Bounds](#mod-bernstein-bounds), [Uniform](#mod-bernstein-uniform), [Joint.Base](#mod-joint-base) |
| <a name="mod-bernstein-transport"></a>[`Transport`](../Landau/Bernstein/Transport.lean) | The commuting velocity vector fields in physical coordinates | [Words](#mod-bernstein-words), [Construction.Classical](#mod-construction-classical), [Data.Sobolev](#mod-data-sobolev), [Joint.Regular](#mod-joint-regular) | — |
| <a name="mod-bernstein-uniform"></a>[`Uniform`](../Landau/Bernstein/Uniform.lean) | Estimates on the delayed approximations | [Time](#mod-bernstein-time) | [Bootstrap](#mod-bernstein-bootstrap), [Limit.Bounds](#mod-limit-bounds) |
| <a name="mod-bernstein-words"></a>[`Words`](../Landau/Bernstein/Words.lean) | Calculus of words in Z and W | [Landau.Basic](#mod-basic), [Landau.Operators](#mod-operators) | [Energy](#mod-bernstein-energy), [Leibniz](#mod-bernstein-leibniz), [Transport](#mod-bernstein-transport), [Coefficient.Near](#mod-coefficient-near), [Coefficient.Product](#mod-coefficient-product), [Construction.Profile](#mod-construction-profile), [Data.Coordinates](#mod-data-coordinates), [Diffusion.Positivity](#mod-diffusion-positivity), [Galerkin.Boundary](#mod-galerkin-boundary), [Singularity.Symmetry](#mod-singularity-symmetry) |

[Back to groups](#groups)

### ChallengeStatement

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-challengestatement-main"></a>[`Main`](../Landau/ChallengeStatement/Main.lean) | The standalone statement of Theorem 1 and Remark 2 | [Statement](#mod-challengestatement-statement), [Landau.Bundled](#mod-bundled), [Hydro.Positive](#mod-hydro-positive), [Sobolev.Sharp](#mod-sobolev-sharp), [Threshold.Holder](#mod-threshold-holder) | — |
| <a name="mod-challengestatement-statement"></a>[`Statement`](../Landau/ChallengeStatement/Statement.lean) | Kinetic focusing in physical variables | — | [Main](#mod-challengestatement-main) |

[Back to groups](#groups)

### Coefficient

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-coefficient-bounds"></a>[`Bounds`](../Landau/Coefficient/Bounds.lean) | Coefficient estimates for the cutoff and uncut equations | [Finite](#mod-coefficient-finite), [Product](#mod-coefficient-product) | [Bernstein.Input](#mod-bernstein-input), [Numeric.Coefficient](#mod-numeric-coefficient) |
| <a name="mod-coefficient-convolution"></a>[`Convolution`](../Landau/Coefficient/Convolution.lean) | The differentiated convolution | [Parts](#mod-coefficient-parts), [Near](#mod-coefficient-near) | [Finite](#mod-coefficient-finite) |
| <a name="mod-coefficient-differentiated"></a>[`Differentiated`](../Landau/Coefficient/Differentiated.lean) | Differentiating a cutoff matrix under a first-order bound | [Quotient](#mod-coefficient-quotient) | [Quadratic](#mod-coefficient-quadratic) |
| <a name="mod-coefficient-finite"></a>[`Finite`](../Landau/Coefficient/Finite.lean) | Differentiation using only the norm of order k | [Convolution](#mod-coefficient-convolution), [Diffusion.Smooth](#mod-diffusion-smooth) | [Bounds](#mod-coefficient-bounds), [Quotient](#mod-coefficient-quotient) |
| <a name="mod-coefficient-near"></a>[`Near`](../Landau/Coefficient/Near.lean) | Comparing local costs near zero relative velocity | [Kernel.Transport](#mod-kernel-transport), [Construction.Cutoff](#mod-construction-cutoff), [Bernstein.Words](#mod-bernstein-words) | [Convolution](#mod-coefficient-convolution) |
| <a name="mod-coefficient-parts"></a>[`Parts`](../Landau/Coefficient/Parts.lean) | Moving spatial derivatives off the translated input | [Truncation](#mod-coefficient-truncation), [Diffusion.Domination](#mod-diffusion-domination) | [Convolution](#mod-coefficient-convolution) |
| <a name="mod-coefficient-product"></a>[`Product`](../Landau/Coefficient/Product.lean) | Finite-order product estimate for weighted words | [Bernstein.Words](#mod-bernstein-words) | [Bounds](#mod-coefficient-bounds) |
| <a name="mod-coefficient-quadratic"></a>[`Quadratic`](../Landau/Coefficient/Quadratic.lean) | The weighted Cauchy–Schwarz estimate under N₁ alone | [Differentiated](#mod-coefficient-differentiated) | [Numeric.CS](#mod-numeric-cs) |
| <a name="mod-coefficient-quotient"></a>[`Quotient`](../Landau/Coefficient/Quotient.lean) | The quotient integral in the first Cauchy–Schwarz estimate | [Diffusion.Quadratic](#mod-diffusion-quadratic), [Finite](#mod-coefficient-finite) | [Differentiated](#mod-coefficient-differentiated) |
| <a name="mod-coefficient-truncation"></a>[`Truncation`](../Landau/Coefficient/Truncation.lean) | Smooth truncation of the Coulomb kernel | [Construction.Cutoff](#mod-construction-cutoff) | [Parts](#mod-coefficient-parts) |

[Back to groups](#groups)

### Conservation

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-conservation-convolution"></a>[`Convolution`](../Landau/Conservation/Convolution.lean) | Classical differentiation of the Coulomb convolution | [Distribution](#mod-conservation-distribution) | [VelocityFlux](#mod-conservation-velocityflux) |
| <a name="mod-conservation-coordinates"></a>[`Coordinates`](../Landau/Conservation/Coordinates.lean) | Coordinate derivatives and integration by parts | [Diffusion.Geometry](#mod-diffusion-geometry) | [Invariant](#mod-conservation-invariant), [Maxwellian.Derivatives](#mod-maxwellian-derivatives) |
| <a name="mod-conservation-decay"></a>[`Decay`](../Landau/Conservation/Decay.lean) | Velocity decay needed for the conservation proof | [Invariant](#mod-conservation-invariant), [Data.Localisation](#mod-data-localisation) | [Localization](#mod-conservation-localization), [Pair](#mod-conservation-pair), [RegularBounds](#mod-conservation-regularbounds), [Data.EntropyPair](#mod-data-entropypair) |
| <a name="mod-conservation-diffusion"></a>[`Diffusion`](../Landau/Conservation/Diffusion.lean) | Removing the regularisation from the diffusion term | [Weak](#mod-conservation-weak) | [Local](#mod-conservation-local), [Pairing](#mod-conservation-pairing) |
| <a name="mod-conservation-dirac"></a>[`Dirac`](../Landau/Conservation/Dirac.lean) | Coulomb divergence identities as equalities of distributions | [Distribution](#mod-conservation-distribution) | — |
| <a name="mod-conservation-distribution"></a>[`Distribution`](../Landau/Conservation/Distribution.lean) | Distributional divergences of the Coulomb kernel | [Drift](#mod-conservation-drift), [Source](#mod-conservation-source) | [Convolution](#mod-conservation-convolution), [Dirac](#mod-conservation-dirac), [Pairing](#mod-conservation-pairing) |
| <a name="mod-conservation-divergence"></a>[`Divergence`](../Landau/Conservation/Divergence.lean) | Divergence identity for the regularised weak form | [Flux](#mod-conservation-flux) | [Weak](#mod-conservation-weak) |
| <a name="mod-conservation-drift"></a>[`Drift`](../Landau/Conservation/Drift.lean) | The singular limit of the drift | [Field](#mod-conservation-field), [Pair](#mod-conservation-pair) | [Distribution](#mod-conservation-distribution) |
| <a name="mod-conservation-entropy"></a>[`Entropy`](../Landau/Conservation/Entropy.lean) | Local entropy dissipation for a velocity slice | [EntropySquare](#mod-conservation-entropysquare) | [Data.EntropyIdentity](#mod-data-entropyidentity) |
| <a name="mod-conservation-entropyfield"></a>[`EntropyField`](../Landau/Conservation/EntropyField.lean) | Using h log h as a test for the distributional identity | [Translation](#mod-conservation-translation), [Data.EntropyPair](#mod-data-entropypair) | [EntropySquare](#mod-conservation-entropysquare) |
| <a name="mod-conservation-entropysquare"></a>[`EntropySquare`](../Landau/Conservation/EntropySquare.lean) | Symmetrisation of the entropy production | [EntropyField](#mod-conservation-entropyfield) | [Entropy](#mod-conservation-entropy) |
| <a name="mod-conservation-equivalence"></a>[`Equivalence`](../Landau/Conservation/Equivalence.lean) | Equivalence of the divergence and nondivergence equations | [VelocityFlux](#mod-conservation-velocityflux), [Physical](#mod-conservation-physical) | — |
| <a name="mod-conservation-field"></a>[`Field`](../Landau/Conservation/Field.lean) | Single integrations by parts for the regularised kernel | [RegularBounds](#mod-conservation-regularbounds) | [Drift](#mod-conservation-drift) |
| <a name="mod-conservation-flux"></a>[`Flux`](../Landau/Conservation/Flux.lean) | Integration by parts in one incoming velocity | [RegularBounds](#mod-conservation-regularbounds) | [Divergence](#mod-conservation-divergence) |
| <a name="mod-conservation-invariant"></a>[`Invariant`](../Landau/Conservation/Invariant.lean) | The collision invariants | [Landau.Basic](#mod-basic), [Coordinates](#mod-conservation-coordinates) | [Decay](#mod-conservation-decay), [Regular](#mod-conservation-regular) |
| <a name="mod-conservation-local"></a>[`Local`](../Landau/Conservation/Local.lean) | Local conservation for the Landau–Coulomb collision operator | [Diffusion](#mod-conservation-diffusion), [Source](#mod-conservation-source) | [Time](#mod-conservation-time) |
| <a name="mod-conservation-localbounds"></a>[`LocalBounds`](../Landau/Conservation/LocalBounds.lean) | Uniform bounds for local moment differentiation | [Time](#mod-conservation-time), [Data.PhaseRegularity](#mod-data-phaseregularity), [Construction.Classical](#mod-construction-classical), [Joint.Smooth](#mod-joint-smooth) | [LocalFlux](#mod-conservation-localflux) |
| <a name="mod-conservation-localcutoff"></a>[`LocalCutoff`](../Landau/Conservation/LocalCutoff.lean) | The spatial cut-off used in the local conservation laws | [LocalLaw](#mod-conservation-locallaw), [Construction.Delay](#mod-construction-delay) | [LocalTail](#mod-conservation-localtail) |
| <a name="mod-conservation-localflux"></a>[`LocalFlux`](../Landau/Conservation/LocalFlux.lean) | The velocity moments and their spatial fluxes | [LocalBounds](#mod-conservation-localbounds), [Uniqueness.Equivariance](#mod-uniqueness-equivariance) | [LocalLaw](#mod-conservation-locallaw) |
| <a name="mod-conservation-localintegration"></a>[`LocalIntegration`](../Landau/Conservation/LocalIntegration.lean) | Testing local conservation with the spatial cut-off | [LocalTail](#mod-conservation-localtail) | [LocalTruncation](#mod-conservation-localtruncation) |
| <a name="mod-conservation-locallaw"></a>[`LocalLaw`](../Landau/Conservation/LocalLaw.lean) | The local conservation laws in physical variables | [LocalFlux](#mod-conservation-localflux), [Linear.Mixed](#mod-linear-mixed) | [LocalCutoff](#mod-conservation-localcutoff) |
| <a name="mod-conservation-locallimit"></a>[`LocalLimit`](../Landau/Conservation/LocalLimit.lean) | Conservation by removal of the spatial cut-off | [LocalTruncation](#mod-conservation-localtruncation), [Statement](#mod-conservation-statement) | [Landau.Bundled](#mod-bundled) |
| <a name="mod-conservation-localtail"></a>[`LocalTail`](../Landau/Conservation/LocalTail.lean) | Uniform disappearance of the spatial flux error | [LocalCutoff](#mod-conservation-localcutoff) | [LocalIntegration](#mod-conservation-localintegration) |
| <a name="mod-conservation-localtruncation"></a>[`LocalTruncation`](../Landau/Conservation/LocalTruncation.lean) | Time evolution of a spatially truncated moment | [LocalIntegration](#mod-conservation-localintegration) | [LocalLimit](#mod-conservation-locallimit) |
| <a name="mod-conservation-localization"></a>[`Localization`](../Landau/Conservation/Localization.lean) | Decay of velocity slices before the focus | [Decay](#mod-conservation-decay), [Data.Moments](#mod-data-moments) | [Physical](#mod-conservation-physical), [Maxwellian.Decay](#mod-maxwellian-decay) |
| <a name="mod-conservation-main"></a>[`Main`](../Landau/Conservation/Main.lean) | Conservation of mass, momentum and energy, including the trace | [Statement](#mod-conservation-statement), [Time](#mod-conservation-time), [Data.Statements](#mod-data-statements) | [Landau.MainTheorem](#mod-maintheorem), [Numeric.Moments](#mod-numeric-moments) |
| <a name="mod-conservation-mass"></a>[`Mass`](../Landau/Conservation/Mass.lean) | Mass of the regularised source | [Regular](#mod-conservation-regular) | [Source](#mod-conservation-source), [Numeric.Radial](#mod-numeric-radial) |
| <a name="mod-conservation-moving"></a>[`Moving`](../Landau/Conservation/Moving.lean) | Integrable moment densities in moving coordinates | [Physical](#mod-conservation-physical) | [Time](#mod-conservation-time), [Data.EntropyLog](#mod-data-entropylog) |
| <a name="mod-conservation-pair"></a>[`Pair`](../Landau/Conservation/Pair.lean) | Absolute integrability on pairs of velocities | [Decay](#mod-conservation-decay), [Data.Shear](#mod-data-shear), [Diffusion.Change](#mod-diffusion-change) | [Drift](#mod-conservation-drift), [Weak](#mod-conservation-weak) |
| <a name="mod-conservation-pairing"></a>[`Pairing`](../Landau/Conservation/Pairing.lean) | Pairing a Coulomb kernel entry with two decaying functions | [Distribution](#mod-conservation-distribution), [Diffusion](#mod-conservation-diffusion) | [Translation](#mod-conservation-translation) |
| <a name="mod-conservation-physical"></a>[`Physical`](../Landau/Conservation/Physical.lean) | Velocity decay for the solution of §3 | [Localization](#mod-conservation-localization), [Construction.Equation](#mod-construction-equation), [Bernstein.Contraction](#mod-bernstein-contraction) | [Equivalence](#mod-conservation-equivalence), [Moving](#mod-conservation-moving) |
| <a name="mod-conservation-regular"></a>[`Regular`](../Landau/Conservation/Regular.lean) | A radial regularisation of the Coulomb matrix | [Invariant](#mod-conservation-invariant), [Diffusion.Average](#mod-diffusion-average) | [Mass](#mod-conservation-mass), [RegularDeriv](#mod-conservation-regularderiv) |
| <a name="mod-conservation-regularbounds"></a>[`RegularBounds`](../Landau/Conservation/RegularBounds.lean) | Bounded coefficients for integration by parts | [RegularDeriv](#mod-conservation-regularderiv), [Decay](#mod-conservation-decay) | [Field](#mod-conservation-field), [Flux](#mod-conservation-flux) |
| <a name="mod-conservation-regularderiv"></a>[`RegularDeriv`](../Landau/Conservation/RegularDeriv.lean) | Divergences of the regularised kernel | [Regular](#mod-conservation-regular) | [RegularBounds](#mod-conservation-regularbounds) |
| <a name="mod-conservation-source"></a>[`Source`](../Landau/Conservation/Source.lean) | The local reaction term as a concentration limit | [Weak](#mod-conservation-weak), [Mass](#mod-conservation-mass) | [Distribution](#mod-conservation-distribution), [Local](#mod-conservation-local) |
| <a name="mod-conservation-statement"></a>[`Statement`](../Landau/Conservation/Statement.lean) | Conservation of the collision invariants | [Landau.Conventions](#mod-conventions) | [LocalLimit](#mod-conservation-locallimit), [Main](#mod-conservation-main), [Landau.Main](#mod-main) |
| <a name="mod-conservation-time"></a>[`Time`](../Landau/Conservation/Time.lean) | Constancy of the moments along the moving equation | [Moving](#mod-conservation-moving), [Local](#mod-conservation-local) | [LocalBounds](#mod-conservation-localbounds), [Main](#mod-conservation-main), [Data.EntropyTime](#mod-data-entropytime) |
| <a name="mod-conservation-translation"></a>[`Translation`](../Landau/Conservation/Translation.lean) | Integration by parts in the simultaneous translation of a pair | [Pairing](#mod-conservation-pairing) | [EntropyField](#mod-conservation-entropyfield), [VelocityFlux](#mod-conservation-velocityflux), [Maxwellian.Collision](#mod-maxwellian-collision) |
| <a name="mod-conservation-velocityflux"></a>[`VelocityFlux`](../Landau/Conservation/VelocityFlux.lean) | The divergence form flux of the physical equation | [Convolution](#mod-conservation-convolution), [Translation](#mod-conservation-translation) | [Equivalence](#mod-conservation-equivalence) |
| <a name="mod-conservation-weak"></a>[`Weak`](../Landau/Conservation/Weak.lean) | Conservation at positive regularisation scale | [Divergence](#mod-conservation-divergence), [Pair](#mod-conservation-pair) | [Diffusion](#mod-conservation-diffusion), [Source](#mod-conservation-source) |

[Back to groups](#groups)

### Construction

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-construction-classical"></a>[`Classical`](../Landau/Construction/Classical.lean) | Pointwise partial derivatives in the kinetic equation | [Equation](#mod-construction-equation) | [Bernstein.Transport](#mod-bernstein-transport), [Conservation.LocalBounds](#mod-conservation-localbounds), [Landau.Main](#mod-main), [Sharp.Norms](#mod-sharp-norms), [Uniqueness.Interior](#mod-uniqueness-interior) |
| <a name="mod-construction-cutoff"></a>[`Cutoff`](../Landau/Construction/Cutoff.lean) | Uniform control of differentiations of the cut-off | [Delay](#mod-construction-delay), [Diffusion.Geometry](#mod-diffusion-geometry) | [Coefficient.Near](#mod-coefficient-near), [Coefficient.Truncation](#mod-coefficient-truncation), [Diffusion.Quadratic](#mod-diffusion-quadratic), [Diffusion.Slab](#mod-diffusion-slab), [Numeric.Cutoff](#mod-numeric-cutoff) |
| <a name="mod-construction-delay"></a>[`Delay`](../Landau/Construction/Delay.lean) | The delayed and spatially truncated problem | [Estimates](#mod-construction-estimates), [Landau.Basic](#mod-basic) | [Approximation.Columns](#mod-approximation-columns), [Bernstein.Time](#mod-bernstein-time), [Conservation.LocalCutoff](#mod-conservation-localcutoff), [Cutoff](#mod-construction-cutoff), [Diffusion.Positivity](#mod-diffusion-positivity) |
| <a name="mod-construction-equation"></a>[`Equation`](../Landau/Construction/Equation.lean) | Equivalence with the physical equation | [Profile](#mod-construction-profile), [Diffusion.Change](#mod-diffusion-change), [Linear.Smooth](#mod-linear-smooth), [Hydro.Main](#mod-hydro-main) | [Conservation.Physical](#mod-conservation-physical), [Classical](#mod-construction-classical), [Exterior.Raw](#mod-exterior-raw), [Maxwellian.Collision](#mod-maxwellian-collision), [Singularity.Symmetry](#mod-singularity-symmetry), [Uniqueness.Hessian](#mod-uniqueness-hessian), [Uniqueness.Rotation](#mod-uniqueness-rotation) |
| <a name="mod-construction-estimates"></a>[`Estimates`](../Landau/Construction/Estimates.lean) | The estimates required of the constructed solution | [Diffusion.Average](#mod-diffusion-average), [Linear.Definitions](#mod-linear-definitions) | [Bernstein.Energy](#mod-bernstein-energy), [Delay](#mod-construction-delay), [Profile](#mod-construction-profile), [Joint.Regular](#mod-joint-regular), [Kernel.Transport](#mod-kernel-transport) |
| <a name="mod-construction-existence"></a>[`Existence`](../Landau/Construction/Existence.lean) | Existence in moving coordinates | [Approximation.Steps](#mod-approximation-steps), [Bernstein.Bootstrap](#mod-bernstein-bootstrap), [Limit.Equation](#mod-limit-equation) | [Landau.MainTheorem](#mod-maintheorem) |
| <a name="mod-construction-profile"></a>[`Profile`](../Landau/Construction/Profile.lean) | Integrating the equation along a characteristic | [Estimates](#mod-construction-estimates), [Bernstein.Words](#mod-bernstein-words) | [Equation](#mod-construction-equation), [Data.PhaseRegularity](#mod-data-phaseregularity), [Focusing.Uniform](#mod-focusing-uniform), [Joint.Relative](#mod-joint-relative), [Numeric.Profile](#mod-numeric-profile), [Singularity.Crude](#mod-singularity-crude), [Singularity.TraceLimit](#mod-singularity-tracelimit) |

[Back to groups](#groups)

### Data

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-data-analytic"></a>[`Analytic`](../Landau/Data/Analytic.lean) | The analytic initial profile | [Landau.Basic](#mod-basic) | [Bernstein.Energy](#mod-bernstein-energy), [LogWeights](#mod-data-logweights), [WeightAlgebra](#mod-data-weightalgebra), [Singularity.IncomingVelocity](#mod-singularity-incomingvelocity), [Threshold.Datum](#mod-threshold-datum) |
| <a name="mod-data-coordinates"></a>[`Coordinates`](../Landau/Data/Coordinates.lean) | From the six coordinate directions to operator norms | [Bernstein.Words](#mod-bernstein-words), [Diffusion.Geometry](#mod-diffusion-geometry) | [LogWeights](#mod-data-logweights), [Weights](#mod-data-weights), [Diffusion.Domination](#mod-diffusion-domination), [Galerkin.Basic](#mod-galerkin-basic), [Galerkin.Cube](#mod-galerkin-cube) |
| <a name="mod-data-dyadic"></a>[`Dyadic`](../Landau/Data/Dyadic.lean) | Logarithmic integrability in three dimensions | [Landau.Basic](#mod-basic) | [Radial](#mod-data-radial) |
| <a name="mod-data-entropy"></a>[`Entropy`](../Landau/Data/Entropy.lean) | Absolute entropy and second moments | [PhaseRegularity](#mod-data-phaseregularity), [Hydro.Profile](#mod-hydro-profile) | [EntropyTrace](#mod-data-entropytrace), [Landau.MainTheorem](#mod-maintheorem) |
| <a name="mod-data-entropydissipation"></a>[`EntropyDissipation`](../Landau/Data/EntropyDissipation.lean) | Integrability of the three-fold entropy production | [EntropyRate](#mod-data-entropyrate) | [EntropyIdentity](#mod-data-entropyidentity) |
| <a name="mod-data-entropygradient"></a>[`EntropyGradient`](../Landau/Data/EntropyGradient.lean) | Estimating entropy production by the velocity gradient | [EntropyIdentity](#mod-data-entropyidentity), [Kernel.Transport](#mod-kernel-transport) | — |
| <a name="mod-data-entropyidentity"></a>[`EntropyIdentity`](../Landau/Data/EntropyIdentity.lean) | Entropy identity through the focusing time | [EntropyDissipation](#mod-data-entropydissipation), [Conservation.Entropy](#mod-conservation-entropy) | [Landau.Consequences](#mod-consequences), [EntropyGradient](#mod-data-entropygradient), [Numeric.Dissipation](#mod-numeric-dissipation) |
| <a name="mod-data-entropylog"></a>[`EntropyLog`](../Landau/Data/EntropyLog.lean) | Logarithmic growth and the entropy test | [EntropyPair](#mod-data-entropypair), [Conservation.Moving](#mod-conservation-moving) | [EntropyTime](#mod-data-entropytime), [Numeric.Integrals](#mod-numeric-integrals) |
| <a name="mod-data-entropypair"></a>[`EntropyPair`](../Landau/Data/EntropyPair.lean) | The velocity pair in the entropy identity | [Conservation.Decay](#mod-conservation-decay) | [Conservation.EntropyField](#mod-conservation-entropyfield), [EntropyLog](#mod-data-entropylog) |
| <a name="mod-data-entropyrate"></a>[`EntropyRate`](../Landau/Data/EntropyRate.lean) | The time rate in the entropy identity | [EntropyTime](#mod-data-entropytime), [Singularity.FineRates](#mod-singularity-finerates) | [EntropyDissipation](#mod-data-entropydissipation) |
| <a name="mod-data-entropytime"></a>[`EntropyTime`](../Landau/Data/EntropyTime.lean) | Differentiating the entropy on pre-focusing time intervals | [EntropyLog](#mod-data-entropylog), [EntropyTrace](#mod-data-entropytrace), [Conservation.Time](#mod-conservation-time) | [EntropyRate](#mod-data-entropyrate) |
| <a name="mod-data-entropytrace"></a>[`EntropyTrace`](../Landau/Data/EntropyTrace.lean) | Convergence of entropy at the focusing time | [Entropy](#mod-data-entropy), [Trace](#mod-data-trace) | [EntropyTime](#mod-data-entropytime), [Numeric.Entropy](#mod-numeric-entropy) |
| <a name="mod-data-euler"></a>[`Euler`](../Landau/Data/Euler.lean) | The scaling vector field on derivatives of the logarithmic bracket | [WeightAlgebra](#mod-data-weightalgebra), [Landau.Operators](#mod-operators) | — |
| <a name="mod-data-focustrace"></a>[`FocusTrace`](../Landau/Data/FocusTrace.lean) | The first derivative of the trace | [UniformShear](#mod-data-uniformshear) | [TraceC1](#mod-data-tracec1), [Joint.Relative](#mod-joint-relative), [Singularity.TraceDirections](#mod-singularity-tracedirections) |
| <a name="mod-data-localg"></a>[`LocalG`](../Landau/Data/LocalG.lean) | Unscaled derivatives of the transported profile | [Weights](#mod-data-weights), [Singularity.Crude](#mod-singularity-crude) | [LocalY](#mod-data-localy), [Singularity.CoefficientBound](#mod-singularity-coefficientbound) |
| <a name="mod-data-localy"></a>[`LocalY`](../Landau/Data/LocalY.lean) | Commuting spatial derivatives past the physical velocity Hessian | [LocalG](#mod-data-localg) | [Singularity.FineRates](#mod-singularity-finerates) |
| <a name="mod-data-localisation"></a>[`Localisation`](../Landau/Data/Localisation.lean) | The algebraic localisation | [Landau.Basic](#mod-basic) | [Conservation.Decay](#mod-conservation-decay), [Moments](#mod-data-moments), [Hydro.Majorant](#mod-hydro-majorant), [Numeric.Radial](#mod-numeric-radial) |
| <a name="mod-data-logweights"></a>[`LogWeights`](../Landau/Data/LogWeights.lean) | Logarithmic derivatives of the localisation scale | [Analytic](#mod-data-analytic), [Coordinates](#mod-data-coordinates) | — |
| <a name="mod-data-mixedtrace"></a>[`MixedTrace`](../Landau/Data/MixedTrace.lean) | Limits of mixed words at the focusing time | [SpatialRhs](#mod-data-spatialrhs), [Radial](#mod-data-radial) | [UniformShear](#mod-data-uniformshear), [Singularity.Curvature](#mod-singularity-curvature) |
| <a name="mod-data-moments"></a>[`Moments`](../Landau/Data/Moments.lean) | Phase-space majorants for the Landau datum | [Localisation](#mod-data-localisation), [Radial](#mod-data-radial), [Shear](#mod-data-shear) | [Conservation.Localization](#mod-conservation-localization), [Sobolev](#mod-data-sobolev), [Threshold.Datum](#mod-threshold-datum) |
| <a name="mod-data-movingbound"></a>[`MovingBound`](../Landau/Data/MovingBound.lean) | A moving integrable bound for the shear | [Shear](#mod-data-shear) | [PhaseRegularity](#mod-data-phaseregularity) |
| <a name="mod-data-phaseregularity"></a>[`PhaseRegularity`](../Landau/Data/PhaseRegularity.lean) | Passing to physical H² and Cᵦ² bounds | [Construction.Profile](#mod-construction-profile), [MovingBound](#mod-data-movingbound), [Sobolev](#mod-data-sobolev) | [Conservation.LocalBounds](#mod-conservation-localbounds), [Entropy](#mod-data-entropy), [UniformShear](#mod-data-uniformshear), [Sobolev.Main](#mod-sobolev-main) |
| <a name="mod-data-radial"></a>[`Radial`](../Landau/Data/Radial.lean) | The three borderline weights in the datum | [Dyadic](#mod-data-dyadic) | [MixedTrace](#mod-data-mixedtrace), [Moments](#mod-data-moments), [Numeric.Partner](#mod-numeric-partner), [Numeric.Radial](#mod-numeric-radial), [Numeric.RootPotential](#mod-numeric-rootpotential), [Uniqueness.Slab](#mod-uniqueness-slab) |
| <a name="mod-data-shear"></a>[`Shear`](../Landau/Data/Shear.lean) | Change of variables along free characteristics | [Landau.Conventions](#mod-conventions) | [Conservation.Pair](#mod-conservation-pair), [Moments](#mod-data-moments), [MovingBound](#mod-data-movingbound), [Maxwellian.Example](#mod-maxwellian-example) |
| <a name="mod-data-sobolev"></a>[`Sobolev`](../Landau/Data/Sobolev.lean) | Small H² and Cᵦ² initial data | [Moments](#mod-data-moments), [Statements](#mod-data-statements), [Weights](#mod-data-weights) | [Bernstein.Transport](#mod-bernstein-transport), [PhaseRegularity](#mod-data-phaseregularity), [Numeric.Norm](#mod-numeric-norm) |
| <a name="mod-data-spatialrates"></a>[`SpatialRates`](../Landau/Data/SpatialRates.lean) | The integrable loss for one unscaled spatial derivative | [Singularity.FineRates](#mod-singularity-finerates) | [SpatialRhs](#mod-data-spatialrhs) |
| <a name="mod-data-spatialrhs"></a>[`SpatialRhs`](../Landau/Data/SpatialRhs.lean) | Improved estimate with a single spatial derivative | [SpatialRates](#mod-data-spatialrates), [Singularity.FineRhs](#mod-singularity-finerhs) | [MixedTrace](#mod-data-mixedtrace), [Singularity.Translation](#mod-singularity-translation) |
| <a name="mod-data-statements"></a>[`Statements`](../Landau/Data/Statements.lean) | Initial and solution norms in Theorem 1 | [Landau.Conventions](#mod-conventions) | [Conservation.Main](#mod-conservation-main), [Sobolev](#mod-data-sobolev), [Hydro.AwayBounds](#mod-hydro-awaybounds), [Landau.Main](#mod-main), [Sobolev.Bounded](#mod-sobolev-bounded), [Sobolev.Phase](#mod-sobolev-phase) |
| <a name="mod-data-trace"></a>[`Trace`](../Landau/Data/Trace.lean) | Energy-weighted L¹ convergence and the physical trace | [TraceC1](#mod-data-tracec1) | [EntropyTrace](#mod-data-entropytrace), [Exterior.Raw](#mod-exterior-raw), [Focusing.Cusp](#mod-focusing-cusp), [Sobolev.Extension](#mod-sobolev-extension) |
| <a name="mod-data-tracec1"></a>[`TraceC1`](../Landau/Data/TraceC1.lean) | Uniform convergence of the physical field and its derivatives | [FocusTrace](#mod-data-focustrace) | [Trace](#mod-data-trace), [Sharp.Upper](#mod-sharp-upper) |
| <a name="mod-data-uniformshear"></a>[`UniformShear`](../Landau/Data/UniformShear.lean) | Uniform convergence under a vanishing shear | [MixedTrace](#mod-data-mixedtrace), [PhaseRegularity](#mod-data-phaseregularity) | [FocusTrace](#mod-data-focustrace) |
| <a name="mod-data-weightalgebra"></a>[`WeightAlgebra`](../Landau/Data/WeightAlgebra.lean) | Differentiating the profile at the local spatial scale | [Analytic](#mod-data-analytic) | [Euler](#mod-data-euler), [Weights](#mod-data-weights) |
| <a name="mod-data-weights"></a>[`Weights`](../Landau/Data/Weights.lean) | Profile and weight derivatives of all orders | [Coordinates](#mod-data-coordinates), [WeightAlgebra](#mod-data-weightalgebra) | [Bernstein.Bounds](#mod-bernstein-bounds), [LocalG](#mod-data-localg), [Sobolev](#mod-data-sobolev), [Diffusion.Slab](#mod-diffusion-slab), [Numeric.Weights](#mod-numeric-weights), [Threshold.Schwartz](#mod-threshold-schwartz) |

[Back to groups](#groups)

### Diffusion

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-diffusion-average"></a>[`Average`](../Landau/Diffusion/Average.lean) | Averaging the kernel against a velocity density | [Geometry](#mod-diffusion-geometry) | [Conservation.Regular](#mod-conservation-regular), [Construction.Estimates](#mod-construction-estimates), [Change](#mod-diffusion-change) |
| <a name="mod-diffusion-cs"></a>[`CS`](../Landau/Diffusion/CS.lean) | The commutator with one derivative on the matrix | [Quadratic](#mod-diffusion-quadratic) | [Bernstein.Input](#mod-bernstein-input) |
| <a name="mod-diffusion-change"></a>[`Change`](../Landau/Diffusion/Change.lean) | Absolute convergence and change of velocity variable | [Average](#mod-diffusion-average) | [Conservation.Pair](#mod-conservation-pair), [Construction.Equation](#mod-construction-equation), [Singularity.Convolution](#mod-singularity-convolution), [Singularity.TraceLimit](#mod-singularity-tracelimit), [Threshold.Collision](#mod-threshold-collision) |
| <a name="mod-diffusion-domination"></a>[`Domination`](../Landau/Diffusion/Domination.lean) | Domination on pre-focusing slabs | [Positivity](#mod-diffusion-positivity), [Data.Coordinates](#mod-data-coordinates) | [Coefficient.Parts](#mod-coefficient-parts), [Smooth](#mod-diffusion-smooth), [Joint.Decay](#mod-joint-decay) |
| <a name="mod-diffusion-geometry"></a>[`Geometry`](../Landau/Diffusion/Geometry.lean) | Geometry of the Coulomb matrix | [Landau.Operators](#mod-operators) | [Bernstein.Diffusion](#mod-bernstein-diffusion), [Conservation.Coordinates](#mod-conservation-coordinates), [Construction.Cutoff](#mod-construction-cutoff), [Data.Coordinates](#mod-data-coordinates), [Average](#mod-diffusion-average), [Threshold.Weighted](#mod-threshold-weighted) |
| <a name="mod-diffusion-positivity"></a>[`Positivity`](../Landau/Diffusion/Positivity.lean) | Positivity and the zeroth coefficient estimate | [Construction.Delay](#mod-construction-delay), [Kernel.Transport](#mod-kernel-transport), [Bernstein.Words](#mod-bernstein-words) | [Domination](#mod-diffusion-domination), [Numeric.Profile](#mod-numeric-profile) |
| <a name="mod-diffusion-quadratic"></a>[`Quadratic`](../Landau/Diffusion/Quadratic.lean) | A weighted Cauchy–Schwarz estimate for the diffusion | [Smooth](#mod-diffusion-smooth), [Construction.Cutoff](#mod-construction-cutoff) | [Coefficient.Quotient](#mod-coefficient-quotient), [CS](#mod-diffusion-cs) |
| <a name="mod-diffusion-slab"></a>[`Slab`](../Landau/Diffusion/Slab.lean) | Smooth coefficients on the delayed time slabs | [Smooth](#mod-diffusion-smooth), [Construction.Cutoff](#mod-construction-cutoff), [Data.Weights](#mod-data-weights), [Linear.Smooth](#mod-linear-smooth), [Bernstein.Leibniz](#mod-bernstein-leibniz) | [Approximation.Slab](#mod-approximation-slab), [Limit.Bounds](#mod-limit-bounds) |
| <a name="mod-diffusion-smooth"></a>[`Smooth`](../Landau/Diffusion/Smooth.lean) | Differentiation of the matrix in the moving variables | [Domination](#mod-diffusion-domination) | [Coefficient.Finite](#mod-coefficient-finite), [Quadratic](#mod-diffusion-quadratic), [Slab](#mod-diffusion-slab), [Joint.Spatial](#mod-joint-spatial), [Singularity.UnscaledA](#mod-singularity-unscaleda) |

[Back to groups](#groups)

### Exterior

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-exterior-fields"></a>[`Fields`](../Landau/Exterior/Fields.lean) | Locally uniform convergence of the hydrodynamic fields | [Raw](#mod-exterior-raw) | [Main](#mod-exterior-main) |
| <a name="mod-exterior-main"></a>[`Main`](../Landau/Exterior/Main.lean) | The moments before and at focusing | [Fields](#mod-exterior-fields) | [Landau.Consequences](#mod-consequences) |
| <a name="mod-exterior-raw"></a>[`Raw`](../Landau/Exterior/Raw.lean) | Raw moments away from the focus | [Hydro.Away](#mod-hydro-away), [Construction.Equation](#mod-construction-equation), [Data.Trace](#mod-data-trace) | [Fields](#mod-exterior-fields) |

[Back to groups](#groups)

### Focusing

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-focusing-cusp"></a>[`Cusp`](../Landau/Focusing/Cusp.lean) | The cusp in the spatial derivative of the trace | [Segment](#mod-focusing-segment), [Data.Trace](#mod-data-trace) | [Main](#mod-focusing-main) |
| <a name="mod-focusing-hessian"></a>[`Hessian`](../Landau/Focusing/Hessian.lean) | From curvature growth to the complete spatial Hessian | [Integration](#mod-focusing-integration), [Singularity.Curvature](#mod-singularity-curvature) | [Segment](#mod-focusing-segment) |
| <a name="mod-focusing-integration"></a>[`Integration`](../Landau/Focusing/Integration.lean) | Integrating the Hessian asymptotic | [Uniform](#mod-focusing-uniform) | [Hessian](#mod-focusing-hessian) |
| <a name="mod-focusing-main"></a>[`Main`](../Landau/Focusing/Main.lean) | The three singularity laws | [Cusp](#mod-focusing-cusp), [Singularity.MixedLimit](#mod-singularity-mixedlimit), [Uniqueness.Main](#mod-uniqueness-main) | [Landau.MainTheorem](#mod-maintheorem), [Singularity.TraceExpansions](#mod-singularity-traceexpansions) |
| <a name="mod-focusing-scale"></a>[`Scale`](../Landau/Focusing/Scale.lean) | The intermediate time for the cusp | [Uniform](#mod-focusing-uniform), [Singularity.Consequences](#mod-singularity-consequences) | [Segment](#mod-focusing-segment), [Singularity.PrimitiveLimits](#mod-singularity-primitivelimits) |
| <a name="mod-focusing-scalederivative"></a>[`ScaleDerivative`](../Landau/Focusing/ScaleDerivative.lean) | Logarithmic derivatives of the focusing scales | [Hydro.Ratios](#mod-hydro-ratios), [Kernel.Sizes](#mod-kernel-sizes) | — |
| <a name="mod-focusing-segment"></a>[`Segment`](../Landau/Focusing/Segment.lean) | The gradient on the intermediate slice | [Hessian](#mod-focusing-hessian), [Scale](#mod-focusing-scale), [Singularity.Interpolation](#mod-singularity-interpolation) | [Cusp](#mod-focusing-cusp) |
| <a name="mod-focusing-uniform"></a>[`Uniform`](../Landau/Focusing/Uniform.lean) | Uniformity of the leading derivative on earlier times | [Singularity.ScaleLimits](#mod-singularity-scalelimits), [Construction.Profile](#mod-construction-profile) | [Integration](#mod-focusing-integration), [Scale](#mod-focusing-scale) |

[Back to groups](#groups)

### Galerkin

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-galerkin-basic"></a>[`Basic`](../Landau/Galerkin/Basic.lean) | The Fourier–Galerkin problem in §3.1 | [Bernstein.Energy](#mod-bernstein-energy), [Data.Coordinates](#mod-data-coordinates), [Linear.Definitions](#mod-linear-definitions) | [Expansion](#mod-galerkin-expansion), [Frequencies](#mod-galerkin-frequencies), [Project](#mod-galerkin-project), [Projection](#mod-galerkin-projection) |
| <a name="mod-galerkin-boundary"></a>[`Boundary`](../Landau/Galerkin/Boundary.lean) | Integration by parts on a compact Galerkin box | [Bernstein.Words](#mod-bernstein-words) | [Divergence](#mod-galerkin-divergence), [Fourier](#mod-galerkin-fourier) |
| <a name="mod-galerkin-cauchy"></a>[`Cauchy`](../Landau/Galerkin/Cauchy.lean) | Cauchy estimates for the Fourier solutions on a closed slab | [RhsBound](#mod-galerkin-rhsbound), [Embedding](#mod-galerkin-embedding) | [Main](#mod-galerkin-main) |
| <a name="mod-galerkin-characters"></a>[`Characters`](../Landau/Galerkin/Characters.lean) | Complex form and orthogonality of the real Fourier projection | [Modes](#mod-galerkin-modes) | [Completeness](#mod-galerkin-completeness), [Fourier](#mod-galerkin-fourier) |
| <a name="mod-galerkin-commutator"></a>[`Commutator`](../Landau/Galerkin/Commutator.lean) | The pointwise Galerkin energy estimates | [HitBounds](#mod-galerkin-hitbounds) | [Estimate](#mod-galerkin-estimate) |
| <a name="mod-galerkin-completeness"></a>[`Completeness`](../Landau/Galerkin/Completeness.lean) | Completeness of the Fourier projectors on the phase box | [TorusLimit](#mod-galerkin-toruslimit), [Characters](#mod-galerkin-characters) | [Tail](#mod-galerkin-tail), [Uniform](#mod-galerkin-uniform) |
| <a name="mod-galerkin-convergence"></a>[`Convergence`](../Landau/Galerkin/Convergence.lean) | Convergence in every spatial Sobolev norm on a closed slab | [Error](#mod-galerkin-error), [Stability](#mod-galerkin-stability), [Tails](#mod-galerkin-tails) | [DerivativeLimit](#mod-galerkin-derivativelimit), [Main](#mod-galerkin-main) |
| <a name="mod-galerkin-cube"></a>[`Cube`](../Landau/Galerkin/Cube.lean) | Phase cubes and the unit torus | [Data.Coordinates](#mod-data-coordinates) | [Embedding](#mod-galerkin-embedding), [Modes](#mod-galerkin-modes) |
| <a name="mod-galerkin-derivativelimit"></a>[`DerivativeLimit`](../Landau/Galerkin/DerivativeLimit.lean) | Convergence of time derivatives in the Fourier scheme | [Convergence](#mod-galerkin-convergence), [RhsBound](#mod-galerkin-rhsbound) | — |
| <a name="mod-galerkin-difference"></a>[`Difference`](../Landau/Galerkin/Difference.lean) | Comparing different Fourier cutoffs | [Stability](#mod-galerkin-stability), [Error](#mod-galerkin-error) | [RhsBound](#mod-galerkin-rhsbound) |
| <a name="mod-galerkin-divergence"></a>[`Divergence`](../Landau/Galerkin/Divergence.lean) | The double divergence of the column product | [Boundary](#mod-galerkin-boundary), [Expansion](#mod-galerkin-expansion), [Linear.Calculus](#mod-linear-calculus) | [Parts](#mod-galerkin-parts) |
| <a name="mod-galerkin-embedding"></a>[`Embedding`](../Landau/Galerkin/Embedding.lean) | Pointwise Sobolev estimates on a closed phase cube | [Cube](#mod-galerkin-cube), [HitBounds](#mod-galerkin-hitbounds), [Energy](#mod-galerkin-energy) | [Cauchy](#mod-galerkin-cauchy) |
| <a name="mod-galerkin-energy"></a>[`Energy`](../Landau/Galerkin/Energy.lean) | Differentiation of the Galerkin energy | [Project](#mod-galerkin-project), [Projection](#mod-galerkin-projection), [Linear.Mixed](#mod-linear-mixed), [Linear.Operator](#mod-linear-operator) | [Embedding](#mod-galerkin-embedding), [Error](#mod-galerkin-error), [Estimate](#mod-galerkin-estimate), [Power](#mod-galerkin-power), [Uniform](#mod-galerkin-uniform) |
| <a name="mod-galerkin-error"></a>[`Error`](../Landau/Galerkin/Error.lean) | Exact error equation for the Galerkin approximation | [Energy](#mod-galerkin-energy) | [Convergence](#mod-galerkin-convergence), [Difference](#mod-galerkin-difference) |
| <a name="mod-galerkin-estimate"></a>[`Estimate`](../Landau/Galerkin/Estimate.lean) | Uniform Sobolev energy estimates | [Commutator](#mod-galerkin-commutator), [Energy](#mod-galerkin-energy), [Principal](#mod-galerkin-principal) | [Stability](#mod-galerkin-stability) |
| <a name="mod-galerkin-expansion"></a>[`Expansion`](../Landau/Galerkin/Expansion.lean) | Phase-coordinate expansion of the Galerkin operator | [Basic](#mod-galerkin-basic), [Joint.Differential](#mod-joint-differential) | [Divergence](#mod-galerkin-divergence), [Hits](#mod-galerkin-hits) |
| <a name="mod-galerkin-fieldbounds"></a>[`FieldBounds`](../Landau/Galerkin/FieldBounds.lean) | Uniform bounds for the columns of the Galerkin equation | [Bernstein.Energy](#mod-bernstein-energy), [Bernstein.Leibniz](#mod-bernstein-leibniz), [Joint.Differential](#mod-joint-differential), [Linear.Smooth](#mod-linear-smooth) | [Hits](#mod-galerkin-hits) |
| <a name="mod-galerkin-fixedpoint"></a>[`FixedPoint`](../Landau/Galerkin/FixedPoint.lean) | The coefficient ODE on an entire closed interval | [Linear.Mixed](#mod-linear-mixed) | [ODE](#mod-galerkin-ode) |
| <a name="mod-galerkin-fourier"></a>[`Fourier`](../Landau/Galerkin/Fourier.lean) | Fourier projection and differentiation in §3.1 | [Characters](#mod-galerkin-characters), [Boundary](#mod-galerkin-boundary) | [Power](#mod-galerkin-power), [Uniform](#mod-galerkin-uniform) |
| <a name="mod-galerkin-frequencies"></a>[`Frequencies`](../Landau/Galerkin/Frequencies.lean) | Symmetric finite Fourier expansions for §3.1 | [Basic](#mod-galerkin-basic) | [Modes](#mod-galerkin-modes), [TorusLimit](#mod-galerkin-toruslimit) |
| <a name="mod-galerkin-hitbounds"></a>[`HitBounds`](../Landau/Galerkin/HitBounds.lean) | Pointwise bounds for the differentiated Galerkin operator | [Hits](#mod-galerkin-hits) | [Commutator](#mod-galerkin-commutator), [Embedding](#mod-galerkin-embedding) |
| <a name="mod-galerkin-hits"></a>[`Hits`](../Landau/Galerkin/Hits.lean) | Commuting coordinate derivatives with column diffusion | [FieldBounds](#mod-galerkin-fieldbounds), [Expansion](#mod-galerkin-expansion), [Bernstein.Operator](#mod-bernstein-operator) | [HitBounds](#mod-galerkin-hitbounds) |
| <a name="mod-galerkin-limit"></a>[`Limit`](../Landau/Galerkin/Limit.lean) | Passing from the projected problems to the exact evolution | [SmoothLimit](#mod-galerkin-smoothlimit), [Linear.Mixed](#mod-linear-mixed) | [Main](#mod-galerkin-main) |
| <a name="mod-galerkin-main"></a>[`Main`](../Landau/Galerkin/Main.lean) | The linear existence theorem by Fourier–Galerkin approximation | [Cauchy](#mod-galerkin-cauchy), [Convergence](#mod-galerkin-convergence), [ODE](#mod-galerkin-ode), [Limit](#mod-galerkin-limit) | [Linear.Forced](#mod-linear-forced) |
| <a name="mod-galerkin-modes"></a>[`Modes`](../Landau/Galerkin/Modes.lean) | Real modes on the Galerkin cube | [Cube](#mod-galerkin-cube), [Frequencies](#mod-galerkin-frequencies), [Projection](#mod-galerkin-projection) | [Characters](#mod-galerkin-characters), [Wavenumber](#mod-galerkin-wavenumber) |
| <a name="mod-galerkin-ode"></a>[`ODE`](../Landau/Galerkin/ODE.lean) | Solving the finite-dimensional Galerkin equation | [Project](#mod-galerkin-project), [FixedPoint](#mod-galerkin-fixedpoint) | [Main](#mod-galerkin-main) |
| <a name="mod-galerkin-parts"></a>[`Parts`](../Landau/Galerkin/Parts.lean) | The principal integration-by-parts identity for Galerkin approximations | [Divergence](#mod-galerkin-divergence), [Bernstein.Leibniz](#mod-bernstein-leibniz) | [Principal](#mod-galerkin-principal) |
| <a name="mod-galerkin-power"></a>[`Power`](../Landau/Galerkin/Power.lean) | Energy of finite Fourier sums | [Fourier](#mod-galerkin-fourier), [Wavenumber](#mod-galerkin-wavenumber), [Energy](#mod-galerkin-energy) | [Tail](#mod-galerkin-tail) |
| <a name="mod-galerkin-principal"></a>[`Principal`](../Landau/Galerkin/Principal.lean) | Uniform principal estimate for the Galerkin energy | [Parts](#mod-galerkin-parts) | [Estimate](#mod-galerkin-estimate) |
| <a name="mod-galerkin-project"></a>[`Project`](../Landau/Galerkin/Project.lean) | Regularity of the projected linear equation | [Basic](#mod-galerkin-basic), [Linear.Calculus](#mod-linear-calculus) | [Energy](#mod-galerkin-energy), [ODE](#mod-galerkin-ode), [SmoothLimit](#mod-galerkin-smoothlimit) |
| <a name="mod-galerkin-projection"></a>[`Projection`](../Landau/Galerkin/Projection.lean) | Orthogonal projections of the linear equation | [Basic](#mod-galerkin-basic) | [Energy](#mod-galerkin-energy), [Modes](#mod-galerkin-modes) |
| <a name="mod-galerkin-rhsbound"></a>[`RhsBound`](../Landau/Galerkin/RhsBound.lean) | Uniform bounds for the Galerkin time derivatives | [Difference](#mod-galerkin-difference), [Tails](#mod-galerkin-tails) | [Cauchy](#mod-galerkin-cauchy), [DerivativeLimit](#mod-galerkin-derivativelimit) |
| <a name="mod-galerkin-smoothlimit"></a>[`SmoothLimit`](../Landau/Galerkin/SmoothLimit.lean) | Recovering a spatially smooth limit on the whole phase space | [Project](#mod-galerkin-project) | [Limit](#mod-galerkin-limit) |
| <a name="mod-galerkin-stability"></a>[`Stability`](../Landau/Galerkin/Stability.lean) | Stability on a closed slab | [Estimate](#mod-galerkin-estimate) | [Convergence](#mod-galerkin-convergence), [Difference](#mod-galerkin-difference) |
| <a name="mod-galerkin-tail"></a>[`Tail`](../Landau/Galerkin/Tail.lean) | One derivative controls the Fourier tail in §3.1 | [Power](#mod-galerkin-power), [Completeness](#mod-galerkin-completeness) | [Tails](#mod-galerkin-tails) |
| <a name="mod-galerkin-tails"></a>[`Tails`](../Landau/Galerkin/Tails.lean) | Uniform Sobolev estimates for Fourier tails | [Uniform](#mod-galerkin-uniform), [Tail](#mod-galerkin-tail) | [Convergence](#mod-galerkin-convergence), [RhsBound](#mod-galerkin-rhsbound) |
| <a name="mod-galerkin-toruslimit"></a>[`TorusLimit`](../Landau/Galerkin/TorusLimit.lean) | Fourier convergence on the unit phase torus | [Frequencies](#mod-galerkin-frequencies) | [Completeness](#mod-galerkin-completeness) |
| <a name="mod-galerkin-uniform"></a>[`Uniform`](../Landau/Galerkin/Uniform.lean) | Uniform Fourier convergence of the Galerkin data | [Energy](#mod-galerkin-energy), [Completeness](#mod-galerkin-completeness), [Fourier](#mod-galerkin-fourier) | [Tails](#mod-galerkin-tails) |
| <a name="mod-galerkin-wavenumber"></a>[`Wavenumber`](../Landau/Galerkin/Wavenumber.lean) | Comparison of lattice frequency and physical angular frequency | [Modes](#mod-galerkin-modes) | [Power](#mod-galerkin-power) |

[Back to groups](#groups)

### Hydro

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-hydro-away"></a>[`Away`](../Landau/Hydro/Away.lean) | Uniform moment convergence away from the origin | [AwayBounds](#mod-hydro-awaybounds) | [Exterior.Raw](#mod-exterior-raw) |
| <a name="mod-hydro-awaybounds"></a>[`AwayBounds`](../Landau/Hydro/AwayBounds.lean) | Control of the moments outside the focal region | [Slab](#mod-hydro-slab), [Data.Statements](#mod-data-statements) | [Away](#mod-hydro-away) |
| <a name="mod-hydro-envelopes"></a>[`Envelopes`](../Landau/Hydro/Envelopes.lean) | Pointwise envelopes in the hydrodynamic argument | [Slab](#mod-hydro-slab) | — |
| <a name="mod-hydro-fields"></a>[`Fields`](../Landau/Hydro/Fields.lean) | Hydrodynamic fields and the focusing limit | [Landau.Conventions](#mod-conventions) | [Moments](#mod-hydro-moments), [Scaling](#mod-hydro-scaling), [Maxwellian.Example](#mod-maxwellian-example) |
| <a name="mod-hydro-incoming"></a>[`Incoming`](../Landau/Hydro/Incoming.lean) | Incoming particles at the focusing scale | [Main](#mod-hydro-main), [Landau.Main](#mod-main) | — |
| <a name="mod-hydro-main"></a>[`Main`](../Landau/Hydro/Main.lean) | Focusing of the hydrodynamic fields | [Signs](#mod-hydro-signs), [Slab](#mod-hydro-slab) | [Construction.Equation](#mod-construction-equation), [Incoming](#mod-hydro-incoming) |
| <a name="mod-hydro-majorant"></a>[`Majorant`](../Landau/Hydro/Majorant.lean) | Integrable majorant for the scaled moments | [Pointwise](#mod-hydro-pointwise), [Data.Localisation](#mod-data-localisation), [Kernel.Log](#mod-kernel-log) | [Signs](#mod-hydro-signs), [Slab](#mod-hydro-slab) |
| <a name="mod-hydro-moments"></a>[`Moments`](../Landau/Hydro/Moments.lean) | Convergence of velocity moments | [Fields](#mod-hydro-fields) | [Positive](#mod-hydro-positive), [Signs](#mod-hydro-signs), [Slab](#mod-hydro-slab) |
| <a name="mod-hydro-pointwise"></a>[`Pointwise`](../Landau/Hydro/Pointwise.lean) | Pointwise rescaling at the focal length | [Profile](#mod-hydro-profile), [Ratios](#mod-hydro-ratios), [Scaling](#mod-hydro-scaling) | [Majorant](#mod-hydro-majorant) |
| <a name="mod-hydro-positive"></a>[`Positive`](../Landau/Hydro/Positive.lean) | Positivity of the physical density and temperature | [Moments](#mod-hydro-moments) | [ChallengeStatement.Main](#mod-challengestatement-main) |
| <a name="mod-hydro-profile"></a>[`Profile`](../Landau/Hydro/Profile.lean) | Absolute comparison with free transport | [Landau.Basic](#mod-basic) | [Data.Entropy](#mod-data-entropy), [Pointwise](#mod-hydro-pointwise) |
| <a name="mod-hydro-ratios"></a>[`Ratios`](../Landau/Hydro/Ratios.lean) | Rescaling of the profile weights | [Scale](#mod-hydro-scale) | [Focusing.ScaleDerivative](#mod-focusing-scalederivative), [Pointwise](#mod-hydro-pointwise), [Singularity.ScaleLimits](#mod-singularity-scalelimits), [Singularity.TraceSubstitution](#mod-singularity-tracesubstitution) |
| <a name="mod-hydro-scale"></a>[`Scale`](../Landau/Hydro/Scale.lean) | Existence and behaviour of the focusing scales | [Landau.Basic](#mod-basic) | [Ratios](#mod-hydro-ratios), [Scaling](#mod-hydro-scaling), [Kernel.Sizes](#mod-kernel-sizes), [Maxwellian.Example](#mod-maxwellian-example), [Numeric.Radial](#mod-numeric-radial), [Sobolev.Extension](#mod-sobolev-extension) |
| <a name="mod-hydro-scaling"></a>[`Scaling`](../Landau/Hydro/Scaling.lean) | Change of velocity variables | [Fields](#mod-hydro-fields), [Scale](#mod-hydro-scale) | [Pointwise](#mod-hydro-pointwise) |
| <a name="mod-hydro-signs"></a>[`Signs`](../Landau/Hydro/Signs.lean) | The limiting hydrodynamic profile | [Majorant](#mod-hydro-majorant), [Moments](#mod-hydro-moments) | [Main](#mod-hydro-main) |
| <a name="mod-hydro-slab"></a>[`Slab`](../Landau/Hydro/Slab.lean) | Velocity moments before the focus | [Majorant](#mod-hydro-majorant), [Moments](#mod-hydro-moments) | [AwayBounds](#mod-hydro-awaybounds), [Envelopes](#mod-hydro-envelopes), [Main](#mod-hydro-main) |

[Back to groups](#groups)

### Joint

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-joint-algebra"></a>[`Algebra`](../Landau/Joint/Algebra.lean) | Algebra of the slab estimates | [Regular](#mod-joint-regular) | [Decay](#mod-joint-decay) |
| <a name="mod-joint-base"></a>[`Base`](../Landau/Joint/Base.lean) | Unscaled initial stage of the smoothness induction | [Spatial](#mod-joint-spatial), [Bernstein.Time](#mod-bernstein-time) | [Smooth](#mod-joint-smooth) |
| <a name="mod-joint-decay"></a>[`Decay`](../Landau/Joint/Decay.lean) | Polynomial moments of the translated profile | [Algebra](#mod-joint-algebra), [Diffusion.Domination](#mod-diffusion-domination) | [Translation](#mod-joint-translation) |
| <a name="mod-joint-differential"></a>[`Differential`](../Landau/Joint/Differential.lean) | Joint differentials from fixed spatial words | [Spatial](#mod-joint-spatial) | [Galerkin.Expansion](#mod-galerkin-expansion), [Galerkin.FieldBounds](#mod-galerkin-fieldbounds), [Smooth](#mod-joint-smooth) |
| <a name="mod-joint-domination"></a>[`Domination`](../Landau/Joint/Domination.lean) | Uniform domination of differentiated integrands | [Translation](#mod-joint-translation) | [Integral](#mod-joint-integral) |
| <a name="mod-joint-integral"></a>[`Integral`](../Landau/Joint/Integral.lean) | All joint derivatives under the integral | [Domination](#mod-joint-domination) | [Spatial](#mod-joint-spatial) |
| <a name="mod-joint-regular"></a>[`Regular`](../Landau/Joint/Regular.lean) | Joint derivatives with polynomial losses | [Construction.Estimates](#mod-construction-estimates) | [Bernstein.Transport](#mod-bernstein-transport), [Algebra](#mod-joint-algebra) |
| <a name="mod-joint-relative"></a>[`Relative`](../Landau/Joint/Relative.lean) | Uniform convergence after division by P | [Data.FocusTrace](#mod-data-focustrace), [Construction.Profile](#mod-construction-profile) | [Singularity.VelocityUniform](#mod-singularity-velocityuniform) |
| <a name="mod-joint-smooth"></a>[`Smooth`](../Landau/Joint/Smooth.lean) | Smoothness through the initial time | [Base](#mod-joint-base), [Differential](#mod-joint-differential) | [Conservation.LocalBounds](#mod-conservation-localbounds), [Landau.MainTheorem](#mod-maintheorem) |
| <a name="mod-joint-spatial"></a>[`Spatial`](../Landau/Joint/Spatial.lean) | Finite joint differentiability at every spatial order | [Integral](#mod-joint-integral), [Bernstein.Leibniz](#mod-bernstein-leibniz), [Diffusion.Smooth](#mod-diffusion-smooth) | [Base](#mod-joint-base), [Differential](#mod-joint-differential) |
| <a name="mod-joint-translation"></a>[`Translation`](../Landau/Joint/Translation.lean) | The time-dependent translation in the diffusion | [Decay](#mod-joint-decay) | [Domination](#mod-joint-domination) |

[Back to groups](#groups)

### Kernel

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-kernel-bounds"></a>[`Bounds`](../Landau/Kernel/Bounds.lean) | The two Coulomb estimates of §2 | [Cost](#mod-kernel-cost), [Shell](#mod-kernel-shell) | [Transport](#mod-kernel-transport), [Singularity.Convolution](#mod-singularity-convolution) |
| <a name="mod-kernel-control"></a>[`Control`](../Landau/Kernel/Control.lean) | Positive majorants for Coulomb potentials | [Conventions](#mod-kernel-conventions) | [Radial](#mod-kernel-radial) |
| <a name="mod-kernel-conventions"></a>[`Conventions`](../Landau/Kernel/Conventions.lean) | Scalar Coulomb potentials | [Landau.Conventions](#mod-conventions) | [Control](#mod-kernel-control), [Sizes](#mod-kernel-sizes) |
| <a name="mod-kernel-cost"></a>[`Cost`](../Landau/Kernel/Cost.lean) | Paying for two velocity derivatives | [Potential](#mod-kernel-potential) | [Bounds](#mod-kernel-bounds) |
| <a name="mod-kernel-localisation"></a>[`Localisation`](../Landau/Kernel/Localisation.lean) | Two centres of localisation | [Radial](#mod-kernel-radial), [Sizes](#mod-kernel-sizes) | [Shell](#mod-kernel-shell), [Weighted](#mod-kernel-weighted), [Numeric.RootPotential](#mod-numeric-rootpotential) |
| <a name="mod-kernel-log"></a>[`Log`](../Landau/Kernel/Log.lean) | Comparing logarithmic corrections | [Landau.Conventions](#mod-conventions) | [Hydro.Majorant](#mod-hydro-majorant), [Sizes](#mod-kernel-sizes) |
| <a name="mod-kernel-potential"></a>[`Potential`](../Landau/Kernel/Potential.lean) | The critical Coulomb potential | [Weighted](#mod-kernel-weighted) | [Cost](#mod-kernel-cost) |
| <a name="mod-kernel-radial"></a>[`Radial`](../Landau/Kernel/Radial.lean) | The radial majorants in three velocity dimensions | [Control](#mod-kernel-control), [Landau.Basic](#mod-basic) | [Localisation](#mod-kernel-localisation), [Singularity.TraceRemainder](#mod-singularity-traceremainder) |
| <a name="mod-kernel-shell"></a>[`Shell`](../Landau/Kernel/Shell.lean) | Localisation on a single velocity shell | [Localisation](#mod-kernel-localisation) | [Bounds](#mod-kernel-bounds) |
| <a name="mod-kernel-sizes"></a>[`Sizes`](../Landau/Kernel/Sizes.lean) | Sizes of differentiated incoming profiles | [Hydro.Scale](#mod-hydro-scale), [Conventions](#mod-kernel-conventions), [Log](#mod-kernel-log) | [Focusing.ScaleDerivative](#mod-focusing-scalederivative), [Localisation](#mod-kernel-localisation), [Singularity.Crude](#mod-singularity-crude), [Singularity.RadialCurvature](#mod-singularity-radialcurvature), [Singularity.RadialMeasure](#mod-singularity-radialmeasure), [Singularity.ScaleLimits](#mod-singularity-scalelimits) |
| <a name="mod-kernel-transport"></a>[`Transport`](../Landau/Kernel/Transport.lean) | Using the scalar estimates in physical coordinates | [Bounds](#mod-kernel-bounds), [Construction.Estimates](#mod-construction-estimates) | [Coefficient.Near](#mod-coefficient-near), [Data.EntropyGradient](#mod-data-entropygradient), [Diffusion.Positivity](#mod-diffusion-positivity), [Numeric.Kernel](#mod-numeric-kernel), [Uniqueness.Interior](#mod-uniqueness-interior), [Uniqueness.Rotation](#mod-uniqueness-rotation) |
| <a name="mod-kernel-weighted"></a>[`Weighted`](../Landau/Kernel/Weighted.lean) | Incoming profile derivatives in the Coulomb potential | [Localisation](#mod-kernel-localisation) | [Potential](#mod-kernel-potential) |

[Back to groups](#groups)

### Limit

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-limit-algebra"></a>[`Algebra`](../Landau/Limit/Algebra.lean) | Passing nonlinear expressions to the limit | [Bernstein.Operator](#mod-bernstein-operator), [Estimates](#mod-limit-estimates) | [Collision](#mod-limit-collision) |
| <a name="mod-limit-bounds"></a>[`Bounds`](../Landau/Limit/Bounds.lean) | Equicontinuity up to the initial time | [Bernstein.Uniform](#mod-bernstein-uniform), [Diffusion.Slab](#mod-diffusion-slab) | [Extraction](#mod-limit-extraction) |
| <a name="mod-limit-canonical"></a>[`Canonical`](../Landau/Limit/Canonical.lean) | Convergence of the full approximation family | [Subsequence](#mod-limit-subsequence), [Uniqueness.Comparison](#mod-uniqueness-comparison), [Sobolev.Extension](#mod-sobolev-extension) | [CanonicalRhs](#mod-limit-canonicalrhs) |
| <a name="mod-limit-canonicalrhs"></a>[`CanonicalRhs`](../Landau/Limit/CanonicalRhs.lean) | Convergence of the first time derivatives | [Canonical](#mod-limit-canonical) | — |
| <a name="mod-limit-collision"></a>[`Collision`](../Landau/Limit/Collision.lean) | Convergence of the singular collision term | [Algebra](#mod-limit-algebra) | [Equation](#mod-limit-equation) |
| <a name="mod-limit-equation"></a>[`Equation`](../Landau/Limit/Equation.lean) | Recovery of the nonlinear Landau equation | [Collision](#mod-limit-collision), [Linear.Calculus](#mod-linear-calculus) | [Construction.Existence](#mod-construction-existence), [Subsequence](#mod-limit-subsequence), [Numeric.Higher](#mod-numeric-higher) |
| <a name="mod-limit-estimates"></a>[`Estimates`](../Landau/Limit/Estimates.lean) | Passing the pointwise estimates to the limit | [Spatial](#mod-limit-spatial) | [Algebra](#mod-limit-algebra) |
| <a name="mod-limit-extraction"></a>[`Extraction`](../Landau/Limit/Extraction.lean) | Simultaneous compactness in the cut-off index | [Bounds](#mod-limit-bounds) | [Spatial](#mod-limit-spatial) |
| <a name="mod-limit-spatial"></a>[`Spatial`](../Landau/Limit/Spatial.lean) | Spatial regularity and convergence of the delayed slices | [Extraction](#mod-limit-extraction) | [Estimates](#mod-limit-estimates) |
| <a name="mod-limit-subsequence"></a>[`Subsequence`](../Landau/Limit/Subsequence.lean) | A single subsequence for the current and delayed profiles | [Equation](#mod-limit-equation) | [Canonical](#mod-limit-canonical) |

[Back to groups](#groups)

### Linear

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-linear-calculus"></a>[`Calculus`](../Landau/Linear/Calculus.lean) | Slab calculus for the coefficients | [Smooth](#mod-linear-smooth) | [Approximation.Cholesky](#mod-approximation-cholesky), [Galerkin.Divergence](#mod-galerkin-divergence), [Galerkin.Project](#mod-galerkin-project), [Limit.Equation](#mod-limit-equation), [Operator](#mod-linear-operator) |
| <a name="mod-linear-compactness"></a>[`Compactness`](../Landau/Linear/Compactness.lean) | A common limit for all spatial orders | [Consistency](#mod-linear-consistency) | [Derivative](#mod-linear-derivative) |
| <a name="mod-linear-consistency"></a>[`Consistency`](../Landau/Linear/Consistency.lean) | Consistency and equicontinuity of the linear approximation | [Growth](#mod-linear-growth) | [Compactness](#mod-linear-compactness) |
| <a name="mod-linear-definitions"></a>[`Definitions`](../Landau/Linear/Definitions.lean) | Linear problem on a time slab | [Landau.Conventions](#mod-conventions) | [Construction.Estimates](#mod-construction-estimates), [Galerkin.Basic](#mod-galerkin-basic), [Dilation](#mod-linear-dilation), [Grid](#mod-linear-grid), [Smooth](#mod-linear-smooth) |
| <a name="mod-linear-derivative"></a>[`Derivative`](../Landau/Linear/Derivative.lean) | Identifying the spatial derivative of the limit | [Compactness](#mod-linear-compactness) | [Regularity](#mod-linear-regularity) |
| <a name="mod-linear-dilation"></a>[`Dilation`](../Landau/Linear/Dilation.lean) | Dilations on iterated tangent spaces | [Definitions](#mod-linear-definitions) | [Lift](#mod-linear-lift) |
| <a name="mod-linear-euler"></a>[`Euler`](../Landau/Linear/Euler.lean) | Symmetric Euler scheme and its differential | [Grid](#mod-linear-grid), [Lift](#mod-linear-lift) | [Growth](#mod-linear-growth) |
| <a name="mod-linear-existence"></a>[`Existence`](../Landau/Linear/Existence.lean) | Existence for the linear equation on each time slab | [Residual](#mod-linear-residual), [Mixed](#mod-linear-mixed) | — |
| <a name="mod-linear-forced"></a>[`Forced`](../Landau/Linear/Forced.lean) | Linear increments and positivity for the delayed construction | [Operator](#mod-linear-operator), [Galerkin.Main](#mod-galerkin-main), [Bernstein.Maximum](#mod-bernstein-maximum) | [Approximation.Columns](#mod-approximation-columns) |
| <a name="mod-linear-grid"></a>[`Grid`](../Landau/Linear/Grid.lean) | Time grid for the linear approximation | [Definitions](#mod-linear-definitions) | [Euler](#mod-linear-euler) |
| <a name="mod-linear-growth"></a>[`Growth`](../Landau/Linear/Growth.lean) | Bounds uniform in the mesh size | [Euler](#mod-linear-euler), [Stability](#mod-linear-stability) | [Consistency](#mod-linear-consistency) |
| <a name="mod-linear-lift"></a>[`Lift`](../Landau/Linear/Lift.lean) | Coefficients and their tangent lifts | [Dilation](#mod-linear-dilation), [Smooth](#mod-linear-smooth) | [Euler](#mod-linear-euler), [Taylor](#mod-linear-taylor) |
| <a name="mod-linear-mixed"></a>[`Mixed`](../Landau/Linear/Mixed.lean) | Commuting the time derivative and spatial derivatives | [Smooth](#mod-linear-smooth) | [Bernstein.Time](#mod-bernstein-time), [Conservation.LocalLaw](#mod-conservation-locallaw), [Galerkin.Energy](#mod-galerkin-energy), [Galerkin.FixedPoint](#mod-galerkin-fixedpoint), [Galerkin.Limit](#mod-galerkin-limit), [Existence](#mod-linear-existence) |
| <a name="mod-linear-operator"></a>[`Operator`](../Landau/Linear/Operator.lean) | Slab calculus for the second order operator | [Calculus](#mod-linear-calculus), [Taylor](#mod-linear-taylor) | [Galerkin.Energy](#mod-galerkin-energy), [Forced](#mod-linear-forced) |
| <a name="mod-linear-regularity"></a>[`Regularity`](../Landau/Linear/Regularity.lean) | All spatial orders for the linear equation | [Derivative](#mod-linear-derivative) | [Residual](#mod-linear-residual) |
| <a name="mod-linear-residual"></a>[`Residual`](../Landau/Linear/Residual.lean) | Passage of the directional Hessians through the Euler step | [Regularity](#mod-linear-regularity) | [Existence](#mod-linear-existence) |
| <a name="mod-linear-slab"></a>[`Slab`](../Landau/Linear/Slab.lean) | Restriction and gluing of spatially smooth families | [Smooth](#mod-linear-smooth) | [Approximation.Slab](#mod-approximation-slab) |
| <a name="mod-linear-smooth"></a>[`Smooth`](../Landau/Linear/Smooth.lean) | Spatial differentiability on a time slab | [Definitions](#mod-linear-definitions) | [Construction.Equation](#mod-construction-equation), [Diffusion.Slab](#mod-diffusion-slab), [Galerkin.FieldBounds](#mod-galerkin-fieldbounds), [Calculus](#mod-linear-calculus), [Lift](#mod-linear-lift), [Mixed](#mod-linear-mixed), [Slab](#mod-linear-slab) |
| <a name="mod-linear-stability"></a>[`Stability`](../Landau/Linear/Stability.lean) | Stability of a symmetric step under repeated differentiation | [Taylor](#mod-linear-taylor) | [Growth](#mod-linear-growth) |
| <a name="mod-linear-taylor"></a>[`Taylor`](../Landau/Linear/Taylor.lean) | Taylor estimates in a fixed direction | [Lift](#mod-linear-lift) | [Operator](#mod-linear-operator), [Stability](#mod-linear-stability) |

[Back to groups](#groups)

### Maxwellian

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-maxwellian-collision"></a>[`Collision`](../Landau/Maxwellian/Collision.lean) | Pointwise cancellation for the local Maxwellian | [Decay](#mod-maxwellian-decay), [Conservation.Translation](#mod-conservation-translation), [Construction.Equation](#mod-construction-equation) | — |
| <a name="mod-maxwellian-decay"></a>[`Decay`](../Landau/Maxwellian/Decay.lean) | Absolute convergence for the local Maxwellian | [Derivatives](#mod-maxwellian-derivatives), [Conservation.Localization](#mod-conservation-localization) | [Collision](#mod-maxwellian-collision) |
| <a name="mod-maxwellian-derivatives"></a>[`Derivatives`](../Landau/Maxwellian/Derivatives.lean) | Exact velocity derivatives of the local Maxwellian | [Example](#mod-maxwellian-example), [Conservation.Coordinates](#mod-conservation-coordinates) | [Decay](#mod-maxwellian-decay) |
| <a name="mod-maxwellian-example"></a>[`Example`](../Landau/Maxwellian/Example.lean) | The local Maxwellian example | [Hydro.Fields](#mod-hydro-fields), [Hydro.Scale](#mod-hydro-scale), [Data.Shear](#mod-data-shear) | [Derivatives](#mod-maxwellian-derivatives) |

[Back to groups](#groups)

### Numeric

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-numeric-bootstrap"></a>[`Bootstrap`](../Landau/Numeric/Bootstrap.lean) | A numerical amplitude threshold for Bernstein's method | [Comparison](#mod-numeric-comparison), [Coefficient](#mod-numeric-coefficient), [CS](#mod-numeric-cs), [Weights](#mod-numeric-weights) | [Main](#mod-numeric-main) |
| <a name="mod-numeric-cs"></a>[`CS`](../Landau/Numeric/CS.lean) | A numerical constant in the one-derivative quadratic estimate | [Cutoff](#mod-numeric-cutoff), [Kernel](#mod-numeric-kernel), [Coefficient.Quadratic](#mod-coefficient-quadratic) | [Bootstrap](#mod-numeric-bootstrap) |
| <a name="mod-numeric-coefficient"></a>[`Coefficient`](../Landau/Numeric/Coefficient.lean) | Numerical low-order bounds for the diffusion coefficients | [Cutoff](#mod-numeric-cutoff), [Partner](#mod-numeric-partner), [Coefficient.Bounds](#mod-coefficient-bounds) | [Bootstrap](#mod-numeric-bootstrap) |
| <a name="mod-numeric-comparison"></a>[`Comparison`](../Landau/Numeric/Comparison.lean) | Explicit constants for the order-two comparison | [Higher](#mod-numeric-higher), [Peak](#mod-numeric-peak) | [Bootstrap](#mod-numeric-bootstrap) |
| <a name="mod-numeric-curvature"></a>[`Curvature`](../Landau/Numeric/Curvature.lean) | Numerical control of the curvature | [Singularity.Curvature](#mod-singularity-curvature) | [Main](#mod-numeric-main) |
| <a name="mod-numeric-cutoff"></a>[`Cutoff`](../Landau/Numeric/Cutoff.lean) | Unit cutoff bounds above a finite approximation index | [Construction.Cutoff](#mod-construction-cutoff) | [CS](#mod-numeric-cs), [Coefficient](#mod-numeric-coefficient) |
| <a name="mod-numeric-datum"></a>[`Datum`](../Landau/Numeric/Datum.lean) | Explicit smallness constant for the initial datum | [Norm](#mod-numeric-norm), [Weights](#mod-numeric-weights) | [Main](#mod-numeric-main) |
| <a name="mod-numeric-dissipation"></a>[`Dissipation`](../Landau/Numeric/Dissipation.lean) | Explicit entropy production constant through the focusing time | [Main](#mod-numeric-main), [Entropy](#mod-numeric-entropy), [Data.EntropyIdentity](#mod-data-entropyidentity) | [Landau.Bundled](#mod-bundled) |
| <a name="mod-numeric-entropy"></a>[`Entropy`](../Landau/Numeric/Entropy.lean) | Explicit bounds for absolute entropy, entropy flux and position | [EntropyBounds](#mod-numeric-entropybounds), [Moments](#mod-numeric-moments), [Data.EntropyTrace](#mod-data-entropytrace) | [Dissipation](#mod-numeric-dissipation) |
| <a name="mod-numeric-entropybounds"></a>[`EntropyBounds`](../Landau/Numeric/EntropyBounds.lean) | Numerical pointwise estimates for absolute entropy and position | [Integrals](#mod-numeric-integrals) | [Entropy](#mod-numeric-entropy) |
| <a name="mod-numeric-higher"></a>[`Higher`](../Landau/Numeric/Higher.lean) | The higher-order bounds with a prescribed low-order constant | [Bernstein.Bootstrap](#mod-bernstein-bootstrap), [Approximation.Steps](#mod-approximation-steps), [Limit.Equation](#mod-limit-equation) | [Comparison](#mod-numeric-comparison) |
| <a name="mod-numeric-integrals"></a>[`Integrals`](../Landau/Numeric/Integrals.lean) | Numerical energy and entropy weights | [Norm](#mod-numeric-norm), [Data.EntropyLog](#mod-data-entropylog) | [EntropyBounds](#mod-numeric-entropybounds), [Moments](#mod-numeric-moments) |
| <a name="mod-numeric-kernel"></a>[`Kernel`](../Landau/Numeric/Kernel.lean) | Numerical evaluation of the Coulomb kernel constant | [Kernel.Transport](#mod-kernel-transport) | [CS](#mod-numeric-cs), [Partner](#mod-numeric-partner), [Profile](#mod-numeric-profile) |
| <a name="mod-numeric-main"></a>[`Main`](../Landau/Numeric/Main.lean) | Numerical choices for the constants in Theorem 1 | [Landau.Consequences](#mod-consequences), [Bootstrap](#mod-numeric-bootstrap), [Curvature](#mod-numeric-curvature), [Datum](#mod-numeric-datum), [Profile](#mod-numeric-profile) | [Dissipation](#mod-numeric-dissipation), [StreamingEquation](#mod-numeric-streamingequation) |
| <a name="mod-numeric-moments"></a>[`Moments`](../Landau/Numeric/Moments.lean) | Explicit mass and energy bounds | [Integrals](#mod-numeric-integrals), [Conservation.Main](#mod-conservation-main) | [Entropy](#mod-numeric-entropy) |
| <a name="mod-numeric-norm"></a>[`Norm`](../Landau/Numeric/Norm.lean) | A numerical bound for the common Sobolev majorant | [Radial](#mod-numeric-radial), [Data.Sobolev](#mod-data-sobolev) | [Datum](#mod-numeric-datum), [Integrals](#mod-numeric-integrals) |
| <a name="mod-numeric-partner"></a>[`Partner`](../Landau/Numeric/Partner.lean) | Velocity gain for the differentiated partner | [Kernel](#mod-numeric-kernel), [Data.Radial](#mod-data-radial) | [Coefficient](#mod-numeric-coefficient) |
| <a name="mod-numeric-peak"></a>[`Peak`](../Landau/Numeric/Peak.lean) | A numerical peak constant at order two | [Bernstein.Comparison](#mod-bernstein-comparison) | [Comparison](#mod-numeric-comparison) |
| <a name="mod-numeric-profile"></a>[`Profile`](../Landau/Numeric/Profile.lean) | A numerical constant for the relative error (1.3) | [Bernstein.Contraction](#mod-bernstein-contraction), [Construction.Profile](#mod-construction-profile), [Diffusion.Positivity](#mod-diffusion-positivity), [Kernel](#mod-numeric-kernel) | [Main](#mod-numeric-main) |
| <a name="mod-numeric-radial"></a>[`Radial`](../Landau/Numeric/Radial.lean) | Numerical bounds for the radial integrals of the datum | [Conservation.Mass](#mod-conservation-mass), [Data.Radial](#mod-data-radial), [Data.Localisation](#mod-data-localisation), [Hydro.Scale](#mod-hydro-scale) | [Norm](#mod-numeric-norm), [RadialTails](#mod-numeric-radialtails) |
| <a name="mod-numeric-radialtails"></a>[`RadialTails`](../Landau/Numeric/RadialTails.lean) | Radial tails of the incoming profile | [Radial](#mod-numeric-radial) | — |
| <a name="mod-numeric-rootpotential"></a>[`RootPotential`](../Landau/Numeric/RootPotential.lean) | A potential bound for the square root of the datum | [Kernel.Localisation](#mod-kernel-localisation), [Data.Radial](#mod-data-radial) | [StreamingEquation](#mod-numeric-streamingequation) |
| <a name="mod-numeric-streaming"></a>[`Streaming`](../Landau/Numeric/Streaming.lean) | A numerical constant for the streaming bound | [StreamingBarrier](#mod-numeric-streamingbarrier) | [Landau.Bundled](#mod-bundled) |
| <a name="mod-numeric-streamingbarrier"></a>[`StreamingBarrier`](../Landau/Numeric/StreamingBarrier.lean) | Comparison for the unscaled first derivatives | [StreamingEquation](#mod-numeric-streamingequation) | [Streaming](#mod-numeric-streaming) |
| <a name="mod-numeric-streamingequation"></a>[`StreamingEquation`](../Landau/Numeric/StreamingEquation.lean) | Numerical estimates for the first unscaled spatial derivative | [Main](#mod-numeric-main), [RootPotential](#mod-numeric-rootpotential) | [StreamingBarrier](#mod-numeric-streamingbarrier) |
| <a name="mod-numeric-weights"></a>[`Weights`](../Landau/Numeric/Weights.lean) | Numerical derivative bounds for the bootstrap | [Data.Weights](#mod-data-weights) | [Bootstrap](#mod-numeric-bootstrap), [Datum](#mod-numeric-datum) |

[Back to groups](#groups)

### Sharp

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-sharp-bounds"></a>[`Bounds`](../Landau/Sharp/Bounds.lean) | Matching lower bounds from the origin | [Upper](#mod-sharp-upper), [Singularity.Statement](#mod-singularity-statement) | [Main](#mod-sharp-main) |
| <a name="mod-sharp-main"></a>[`Main`](../Landau/Sharp/Main.lean) | Supremum asymptotics of the physical derivatives | [Bounds](#mod-sharp-bounds) | [Landau.Consequences](#mod-consequences) |
| <a name="mod-sharp-norms"></a>[`Norms`](../Landau/Sharp/Norms.lean) | Supremum norms of the physical derivatives | [Construction.Classical](#mod-construction-classical) | [Upper](#mod-sharp-upper) |
| <a name="mod-sharp-upper"></a>[`Upper`](../Landau/Sharp/Upper.lean) | Uniform upper bounds for the time derivatives | [Norms](#mod-sharp-norms), [Data.TraceC1](#mod-data-tracec1), [Singularity.ScaleLimits](#mod-singularity-scalelimits), [Singularity.TraceLimit](#mod-singularity-tracelimit) | [Bounds](#mod-sharp-bounds) |

[Back to groups](#groups)

### Singularity

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-singularity-coefficientbound"></a>[`CoefficientBound`](../Landau/Singularity/CoefficientBound.lean) | Growth of unscaled derivatives of the diffusion coefficients | [Convolution](#mod-singularity-convolution), [Data.LocalG](#mod-data-localg) | [FineRates](#mod-singularity-finerates), [UnscaledA](#mod-singularity-unscaleda) |
| <a name="mod-singularity-coefficienterror"></a>[`CoefficientError`](../Landau/Singularity/CoefficientError.lean) | Replacing the solution by the datum in the leading coefficient | [SplitErrors](#mod-singularity-spliterrors) | [Translation](#mod-singularity-translation) |
| <a name="mod-singularity-consequences"></a>[`Consequences`](../Landau/Singularity/Consequences.lean) | Non-extension and failure of twice differentiability | [TimeLaw](#mod-singularity-timelaw) | [Focusing.Scale](#mod-focusing-scale) |
| <a name="mod-singularity-convolution"></a>[`Convolution`](../Landau/Singularity/Convolution.lean) | Pointwise bounds for unscaled differentiated convolutions | [Diffusion.Change](#mod-diffusion-change), [Kernel.Bounds](#mod-kernel-bounds) | [CoefficientBound](#mod-singularity-coefficientbound) |
| <a name="mod-singularity-crude"></a>[`Crude`](../Landau/Singularity/Crude.lean) | Spatial derivatives from the two bounds on the equation | [Construction.Profile](#mod-construction-profile), [Kernel.Sizes](#mod-kernel-sizes) | [Data.LocalG](#mod-data-localg) |
| <a name="mod-singularity-curvature"></a>[`Curvature`](../Landau/Singularity/Curvature.lean) | The coefficient of the singular laws | [MovingHessian](#mod-singularity-movinghessian), [Data.MixedTrace](#mod-data-mixedtrace) | [Focusing.Hessian](#mod-focusing-hessian), [Numeric.Curvature](#mod-numeric-curvature), [Interpolation](#mod-singularity-interpolation), [TimeLaw](#mod-singularity-timelaw), [VelocityHessian](#mod-singularity-velocityhessian) |
| <a name="mod-singularity-fine"></a>[`Fine`](../Landau/Singularity/Fine.lean) | The improved second spatial derivative estimate | [FineRhs](#mod-singularity-finerhs) | [Interpolation](#mod-singularity-interpolation), [SplitErrors](#mod-singularity-spliterrors) |
| <a name="mod-singularity-finerates"></a>[`FineRates`](../Landau/Singularity/FineRates.lean) | Rate arithmetic for two spatial derivatives | [CoefficientBound](#mod-singularity-coefficientbound), [Data.LocalY](#mod-data-localy) | [Data.EntropyRate](#mod-data-entropyrate), [Data.SpatialRates](#mod-data-spatialrates), [FineRhs](#mod-singularity-finerhs) |
| <a name="mod-singularity-finerhs"></a>[`FineRhs`](../Landau/Singularity/FineRhs.lean) | Differentiating the right hand side twice in space | [FineRates](#mod-singularity-finerates), [UnscaledA](#mod-singularity-unscaleda), [Bernstein.Contraction](#mod-bernstein-contraction) | [Data.SpatialRhs](#mod-data-spatialrhs), [Fine](#mod-singularity-fine), [MovingHessian](#mod-singularity-movinghessian) |
| <a name="mod-singularity-incomingvelocity"></a>[`IncomingVelocity`](../Landau/Singularity/IncomingVelocity.lean) | Velocity curvature of the incoming profile | [Symmetry](#mod-singularity-symmetry), [TraceSubstitution](#mod-singularity-tracesubstitution), [Data.Analytic](#mod-data-analytic) | [MovingHessian](#mod-singularity-movinghessian), [RadialData](#mod-singularity-radialdata), [TraceRemainder](#mod-singularity-traceremainder), [VelocityWords](#mod-singularity-velocitywords) |
| <a name="mod-singularity-initialcoefficient"></a>[`InitialCoefficient`](../Landau/Singularity/InitialCoefficient.lean) | Derivatives of the incoming matrix | [MovingHessian](#mod-singularity-movinghessian) | [SplitErrors](#mod-singularity-spliterrors), [TraceCurvature](#mod-singularity-tracecurvature) |
| <a name="mod-singularity-interpolation"></a>[`Interpolation`](../Landau/Singularity/Interpolation.lean) | Spatial interpolation on the zero velocity slice | [Curvature](#mod-singularity-curvature), [Fine](#mod-singularity-fine) | [Focusing.Segment](#mod-focusing-segment), [SpatialEstimates](#mod-singularity-spatialestimates) |
| <a name="mod-singularity-mixedlimit"></a>[`MixedLimit`](../Landau/Singularity/MixedLimit.lean) | The time derivative of the spatial Hessian | [ProductLimits](#mod-singularity-productlimits) | [Focusing.Main](#mod-focusing-main) |
| <a name="mod-singularity-movinghessian"></a>[`MovingHessian`](../Landau/Singularity/MovingHessian.lean) | The Y Hessian at zero velocity | [IncomingVelocity](#mod-singularity-incomingvelocity), [FineRhs](#mod-singularity-finerhs), [ScaleLimits](#mod-singularity-scalelimits), [TraceLimit](#mod-singularity-tracelimit) | [Curvature](#mod-singularity-curvature), [InitialCoefficient](#mod-singularity-initialcoefficient) |
| <a name="mod-singularity-primitivelimits"></a>[`PrimitiveLimits`](../Landau/Singularity/PrimitiveLimits.lean) | Integrating the two endpoint derivative laws | [Focusing.Scale](#mod-focusing-scale), [Symmetry](#mod-singularity-symmetry) | [TraceExpansions](#mod-singularity-traceexpansions) |
| <a name="mod-singularity-productlimits"></a>[`ProductLimits`](../Landau/Singularity/ProductLimits.lean) | Lower order terms in the twice differentiated equation | [SpatialEstimates](#mod-singularity-spatialestimates), [Translation](#mod-singularity-translation), [Bernstein.Diffusion](#mod-bernstein-diffusion) | [MixedLimit](#mod-singularity-mixedlimit) |
| <a name="mod-singularity-radialconstant"></a>[`RadialConstant`](../Landau/Singularity/RadialConstant.lean) | Exact radial constant at the focus | [Landau.Conventions](#mod-conventions) | [TraceSubstitution](#mod-singularity-tracesubstitution) |
| <a name="mod-singularity-radialcurvature"></a>[`RadialCurvature`](../Landau/Singularity/RadialCurvature.lean) | Rescaled radial integral for the curvature of the trace | [TraceSubstitution](#mod-singularity-tracesubstitution), [Kernel.Sizes](#mod-kernel-sizes) | [TraceCurvature](#mod-singularity-tracecurvature) |
| <a name="mod-singularity-radialdata"></a>[`RadialData`](../Landau/Singularity/RadialData.lean) | Scalar differentiation of the incoming spatial profile | [IncomingVelocity](#mod-singularity-incomingvelocity) | [SpatialLaplacian](#mod-singularity-spatiallaplacian) |
| <a name="mod-singularity-radialmeasure"></a>[`RadialMeasure`](../Landau/Singularity/RadialMeasure.lean) | Coulomb integrals at the focus | [RadialTrace](#mod-singularity-radialtrace), [Kernel.Sizes](#mod-kernel-sizes) | [TraceCutoff](#mod-singularity-tracecutoff), [TraceLimit](#mod-singularity-tracelimit) |
| <a name="mod-singularity-radialtrace"></a>[`RadialTrace`](../Landau/Singularity/RadialTrace.lean) | Asymptotic trace of the incoming diffusion matrix | [TraceSubstitution](#mod-singularity-tracesubstitution) | [RadialMeasure](#mod-singularity-radialmeasure) |
| <a name="mod-singularity-scalelimits"></a>[`ScaleLimits`](../Landau/Singularity/ScaleLimits.lean) | Time scales for the singular derivatives | [Hydro.Ratios](#mod-hydro-ratios), [Kernel.Sizes](#mod-kernel-sizes) | [Focusing.Uniform](#mod-focusing-uniform), [Sharp.Upper](#mod-sharp-upper), [MovingHessian](#mod-singularity-movinghessian) |
| <a name="mod-singularity-spatialestimates"></a>[`SpatialEstimates`](../Landau/Singularity/SpatialEstimates.lean) | Intermediate derivatives at v = 0 | [Interpolation](#mod-singularity-interpolation) | [ProductLimits](#mod-singularity-productlimits) |
| <a name="mod-singularity-spatiallaplacian"></a>[`SpatialLaplacian`](../Landau/Singularity/SpatialLaplacian.lean) | The spatial Laplacian of the incoming datum | [RadialData](#mod-singularity-radialdata) | [TraceCurvature](#mod-singularity-tracecurvature) |
| <a name="mod-singularity-spliterrors"></a>[`SplitErrors`](../Landau/Singularity/SplitErrors.lean) | The velocity split in the matrix error estimate | [Fine](#mod-singularity-fine), [InitialCoefficient](#mod-singularity-initialcoefficient) | [CoefficientError](#mod-singularity-coefficienterror) |
| <a name="mod-singularity-statement"></a>[`Statement`](../Landau/Singularity/Statement.lean) | The singular laws of Theorem 1 | [Landau.Conventions](#mod-conventions) | [Landau.Main](#mod-main), [Sharp.Bounds](#mod-sharp-bounds), [TimeLaw](#mod-singularity-timelaw) |
| <a name="mod-singularity-symmetry"></a>[`Symmetry`](../Landau/Singularity/Symmetry.lean) | Consequences of rotational symmetry at the focus | [Construction.Equation](#mod-construction-equation), [Bernstein.Words](#mod-bernstein-words) | [IncomingVelocity](#mod-singularity-incomingvelocity), [PrimitiveLimits](#mod-singularity-primitivelimits) |
| <a name="mod-singularity-timelaw"></a>[`TimeLaw`](../Landau/Singularity/TimeLaw.lean) | Sharp time singularity | [Curvature](#mod-singularity-curvature), [Statement](#mod-singularity-statement) | [Consequences](#mod-singularity-consequences) |
| <a name="mod-singularity-tracecurvature"></a>[`TraceCurvature`](../Landau/Singularity/TraceCurvature.lean) | Spherical reduction for the Hessian of the trace | [SpatialLaplacian](#mod-singularity-spatiallaplacian), [RadialCurvature](#mod-singularity-radialcurvature), [InitialCoefficient](#mod-singularity-initialcoefficient), [Uniqueness.Rotation](#mod-uniqueness-rotation) | [Translation](#mod-singularity-translation) |
| <a name="mod-singularity-tracecutoff"></a>[`TraceCutoff`](../Landau/Singularity/TraceCutoff.lean) | Bounded error at the velocity cutoff | [RadialMeasure](#mod-singularity-radialmeasure) | [TraceRemainder](#mod-singularity-traceremainder) |
| <a name="mod-singularity-tracedirections"></a>[`TraceDirections`](../Landau/Singularity/TraceDirections.lean) | Differentiating the terminal mixed limits | [Data.FocusTrace](#mod-data-focustrace), [TraceLimit](#mod-singularity-tracelimit) | [VelocityTrace](#mod-singularity-velocitytrace) |
| <a name="mod-singularity-traceexpansions"></a>[`TraceExpansions`](../Landau/Singularity/TraceExpansions.lean) | The two axial asymptotics of the focusing trace | [Focusing.Main](#mod-focusing-main), [PrimitiveLimits](#mod-singularity-primitivelimits), [VelocityHessian](#mod-singularity-velocityhessian), [VelocityUniform](#mod-singularity-velocityuniform) | [Landau.Bundled](#mod-bundled) |
| <a name="mod-singularity-tracelimit"></a>[`TraceLimit`](../Landau/Singularity/TraceLimit.lean) | Diffusion trace at the origin | [Construction.Profile](#mod-construction-profile), [Diffusion.Change](#mod-diffusion-change), [RadialMeasure](#mod-singularity-radialmeasure) | [Sharp.Upper](#mod-sharp-upper), [MovingHessian](#mod-singularity-movinghessian), [TraceDirections](#mod-singularity-tracedirections), [TraceRemainder](#mod-singularity-traceremainder) |
| <a name="mod-singularity-traceremainder"></a>[`TraceRemainder`](../Landau/Singularity/TraceRemainder.lean) | The bounded remainder in the radial trace | [IncomingVelocity](#mod-singularity-incomingvelocity), [TraceCutoff](#mod-singularity-tracecutoff), [TraceLimit](#mod-singularity-tracelimit), [Kernel.Radial](#mod-kernel-radial) | — |
| <a name="mod-singularity-tracesubstitution"></a>[`TraceSubstitution`](../Landau/Singularity/TraceSubstitution.lean) | A logarithmic change of variables for the diffusion trace | [RadialConstant](#mod-singularity-radialconstant), [Hydro.Ratios](#mod-hydro-ratios) | [IncomingVelocity](#mod-singularity-incomingvelocity), [RadialCurvature](#mod-singularity-radialcurvature), [RadialTrace](#mod-singularity-radialtrace) |
| <a name="mod-singularity-translation"></a>[`Translation`](../Landau/Singularity/Translation.lean) | Translation of the trace asymptotic to the focusing region | [CoefficientError](#mod-singularity-coefficienterror), [TraceCurvature](#mod-singularity-tracecurvature), [Data.SpatialRhs](#mod-data-spatialrhs) | [ProductLimits](#mod-singularity-productlimits) |
| <a name="mod-singularity-unscaleda"></a>[`UnscaledA`](../Landau/Singularity/UnscaledA.lean) | Differentiated diffusion bounds in unscaled coordinates | [CoefficientBound](#mod-singularity-coefficientbound), [Diffusion.Smooth](#mod-diffusion-smooth) | [FineRhs](#mod-singularity-finerhs) |
| <a name="mod-singularity-velocityhessian"></a>[`VelocityHessian`](../Landau/Singularity/VelocityHessian.lean) | Intrinsic velocity curvature at the focus | [VelocityWords](#mod-singularity-velocitywords), [Curvature](#mod-singularity-curvature), [Uniqueness.Main](#mod-uniqueness-main) | [TraceExpansions](#mod-singularity-traceexpansions) |
| <a name="mod-singularity-velocitytrace"></a>[`VelocityTrace`](../Landau/Singularity/VelocityTrace.lean) | Velocity smoothness at time one | [TraceDirections](#mod-singularity-tracedirections), [Uniqueness.Equivariance](#mod-uniqueness-equivariance) | [VelocityWords](#mod-singularity-velocitywords) |
| <a name="mod-singularity-velocityuniform"></a>[`VelocityUniform`](../Landau/Singularity/VelocityUniform.lean) | Velocity jets in operator norm | [VelocityWords](#mod-singularity-velocitywords), [Joint.Relative](#mod-joint-relative) | [TraceExpansions](#mod-singularity-traceexpansions) |
| <a name="mod-singularity-velocitywords"></a>[`VelocityWords`](../Landau/Singularity/VelocityWords.lean) | Coordinate formulas for every velocity derivative of the trace | [VelocityTrace](#mod-singularity-velocitytrace), [IncomingVelocity](#mod-singularity-incomingvelocity) | [VelocityHessian](#mod-singularity-velocityhessian), [VelocityUniform](#mod-singularity-velocityuniform) |

[Back to groups](#groups)

### Sobolev

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-sobolev-bessel"></a>[`Bessel`](../Landau/Sobolev/Bessel.lean) | Order-two Bessel potentials of classical L² functions | — | [Phase](#mod-sobolev-phase), [Plancherel](#mod-sobolev-plancherel) |
| <a name="mod-sobolev-bounded"></a>[`Bounded`](../Landau/Sobolev/Bounded.lean) | Bounded continuous derivatives in Theorem 1 | [Data.Statements](#mod-data-statements) | [Extension](#mod-sobolev-extension) |
| <a name="mod-sobolev-classical"></a>[`Classical`](../Landau/Sobolev/Classical.lean) | Classical H² derivatives as square-integrable functions | [Phase](#mod-sobolev-phase) | [Embedding](#mod-sobolev-embedding) |
| <a name="mod-sobolev-embedding"></a>[`Embedding`](../Landau/Sobolev/Embedding.lean) | The H² embedding and its quantitative estimate | [Classical](#mod-sobolev-classical) | [Main](#mod-sobolev-main) |
| <a name="mod-sobolev-extension"></a>[`Extension`](../Landau/Sobolev/Extension.lean) | Continuous Cᵦ² trajectory and Cᵦ¹ extension to the focus | [Bounded](#mod-sobolev-bounded), [Data.Trace](#mod-data-trace), [Hydro.Scale](#mod-hydro-scale) | [Landau.Bundled](#mod-bundled), [Limit.Canonical](#mod-limit-canonical) |
| <a name="mod-sobolev-main"></a>[`Main`](../Landau/Sobolev/Main.lean) | Theorem 1 in Mathlib's Fourier-defined H² | [Embedding](#mod-sobolev-embedding), [Data.PhaseRegularity](#mod-data-phaseregularity) | [Landau.Bundled](#mod-bundled), [Sharp](#mod-sobolev-sharp) |
| <a name="mod-sobolev-partial"></a>[`Partial`](../Landau/Sobolev/Partial.lean) | Spatial Fourier sections of an isotropic Sobolev field | [Plancherel](#mod-sobolev-plancherel), [Phase](#mod-sobolev-phase), [Threshold.Endpoint](#mod-threshold-endpoint) | [Sharp](#mod-sobolev-sharp) |
| <a name="mod-sobolev-phase"></a>[`Phase`](../Landau/Sobolev/Phase.lean) | Hilbert realisation of phase space and its classical H² norm | [Data.Statements](#mod-data-statements), [Bessel](#mod-sobolev-bessel) | [Classical](#mod-sobolev-classical), [Partial](#mod-sobolev-partial) |
| <a name="mod-sobolev-plancherel"></a>[`Plancherel`](../Landau/Sobolev/Plancherel.lean) | The pointwise Fourier transform in an isotropic Sobolev norm | [Bessel](#mod-sobolev-bessel) | [Partial](#mod-sobolev-partial) |
| <a name="mod-sobolev-sharp"></a>[`Sharp`](../Landau/Sobolev/Sharp.lean) | Sharp isotropic Sobolev order of the incoming density | [Partial](#mod-sobolev-partial), [Main](#mod-sobolev-main), [Threshold.Sharp](#mod-threshold-sharp) | [ChallengeStatement.Main](#mod-challengestatement-main) |

[Back to groups](#groups)

### Threshold

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-threshold-collision"></a>[`Collision`](../Landau/Threshold/Collision.lean) | Application of the threshold to the free collision matrix | [Weighted](#mod-threshold-weighted), [Diffusion.Change](#mod-diffusion-change) | — |
| <a name="mod-threshold-datum"></a>[`Datum`](../Landau/Threshold/Datum.lean) | The threshold applied to the focusing datum | [Main](#mod-threshold-main), [Data.Moments](#mod-data-moments), [Data.Analytic](#mod-data-analytic) | [Schwartz](#mod-threshold-schwartz), [Weighted](#mod-threshold-weighted) |
| <a name="mod-threshold-endpoint"></a>[`Endpoint`](../Landau/Threshold/Endpoint.lean) | The focusing datum belongs to the endpoint class | [Schwartz](#mod-threshold-schwartz), [Plancherel](#mod-threshold-plancherel) | [Sobolev.Partial](#mod-sobolev-partial), [Sharp](#mod-threshold-sharp) |
| <a name="mod-threshold-fourier"></a>[`Fourier`](../Landau/Threshold/Fourier.lean) | Frequency splitting for an integrable spatial section | [Inversion](#mod-threshold-inversion), [Radial](#mod-threshold-radial) | [Optimize](#mod-threshold-optimize), [Plancherel](#mod-threshold-plancherel) |
| <a name="mod-threshold-holder"></a>[`Holder`](../Landau/Threshold/Holder.lean) | Three-factor Hölder estimate for the free tail | [Main](#mod-threshold-main) | [ChallengeStatement.Main](#mod-challengestatement-main) |
| <a name="mod-threshold-inversion"></a>[`Inversion`](../Landau/Threshold/Inversion.lean) | Almost-everywhere Fourier inversion for the exponent threshold | [Landau.Conventions](#mod-conventions) | [Fourier](#mod-threshold-fourier) |
| <a name="mod-threshold-localization"></a>[`Localization`](../Landau/Threshold/Localization.lean) | Spatial localisation of the focusing datum | [Weighted](#mod-threshold-weighted) | — |
| <a name="mod-threshold-main"></a>[`Main`](../Landau/Threshold/Main.lean) | The exponent two | [Velocity](#mod-threshold-velocity) | [Datum](#mod-threshold-datum), [Holder](#mod-threshold-holder) |
| <a name="mod-threshold-optimize"></a>[`Optimize`](../Landau/Threshold/Optimize.lean) | The interpolation exponent and the critical power | [Fourier](#mod-threshold-fourier) | [Sections](#mod-threshold-sections) |
| <a name="mod-threshold-plancherel"></a>[`Plancherel`](../Landau/Threshold/Plancherel.lean) | The second-order homogeneous seminorm | [Fourier](#mod-threshold-fourier) | [Endpoint](#mod-threshold-endpoint) |
| <a name="mod-threshold-radial"></a>[`Radial`](../Landau/Threshold/Radial.lean) | Exterior radial powers in dimension three | [Landau.Conventions](#mod-conventions) | [Fourier](#mod-threshold-fourier) |
| <a name="mod-threshold-schwartz"></a>[`Schwartz`](../Landau/Threshold/Schwartz.lean) | Schwartz sections of the focusing profile | [Datum](#mod-threshold-datum), [Data.Weights](#mod-data-weights) | [Endpoint](#mod-threshold-endpoint) |
| <a name="mod-threshold-sections"></a>[`Sections`](../Landau/Threshold/Sections.lean) | Energy and homogeneous Sobolev control on spatial sections | [Optimize](#mod-threshold-optimize) | [Velocity](#mod-threshold-velocity) |
| <a name="mod-threshold-sharp"></a>[`Sharp`](../Landau/Threshold/Sharp.lean) | Sharpness of the threshold for the initial family | [Endpoint](#mod-threshold-endpoint) | [Sobolev.Sharp](#mod-sobolev-sharp) |
| <a name="mod-threshold-velocity"></a>[`Velocity`](../Landau/Threshold/Velocity.lean) | Velocity integration and the exponent two | [Sections](#mod-threshold-sections) | [Main](#mod-threshold-main) |
| <a name="mod-threshold-weighted"></a>[`Weighted`](../Landau/Threshold/Weighted.lean) | Velocity weights and the divergent free coefficient | [Datum](#mod-threshold-datum), [Diffusion.Geometry](#mod-diffusion-geometry) | [Collision](#mod-threshold-collision), [Localization](#mod-threshold-localization) |

[Back to groups](#groups)

### Uniqueness

| Module | Title | Imports | Imported by |
| --- | --- | --- | --- |
| <a name="mod-uniqueness-collision"></a>[`Collision`](../Landau/Uniqueness/Collision.lean) | The difference of two collision operators at contact | [Slab](#mod-uniqueness-slab) | [Contact](#mod-uniqueness-contact) |
| <a name="mod-uniqueness-comparison"></a>[`Comparison`](../Landau/Uniqueness/Comparison.lean) | Uniqueness in the class bounded by the focusing profile | [Contact](#mod-uniqueness-contact) | [Limit.Canonical](#mod-limit-canonical), [Main](#mod-uniqueness-main) |
| <a name="mod-uniqueness-contact"></a>[`Contact`](../Landau/Uniqueness/Contact.lean) | Contact in moving coordinates | [Collision](#mod-uniqueness-collision) | [Comparison](#mod-uniqueness-comparison) |
| <a name="mod-uniqueness-equivariance"></a>[`Equivariance`](../Landau/Uniqueness/Equivariance.lean) | Orthogonal equivariance of the full collision operator | [Rotation](#mod-uniqueness-rotation) | [Conservation.LocalFlux](#mod-conservation-localflux), [Singularity.VelocityTrace](#mod-singularity-velocitytrace), [Main](#mod-uniqueness-main) |
| <a name="mod-uniqueness-hessian"></a>[`Hessian`](../Landau/Uniqueness/Hessian.lean) | Velocity tests for uniqueness | [Bernstein.Contraction](#mod-bernstein-contraction), [Construction.Equation](#mod-construction-equation) | [Slab](#mod-uniqueness-slab) |
| <a name="mod-uniqueness-interior"></a>[`Interior`](../Landau/Uniqueness/Interior.lean) | Competitors with the equation only at positive times | [Construction.Classical](#mod-construction-classical), [Kernel.Transport](#mod-kernel-transport) | [Slab](#mod-uniqueness-slab) |
| <a name="mod-uniqueness-main"></a>[`Main`](../Landau/Uniqueness/Main.lean) | Uniqueness and simultaneous rotation invariance | [Comparison](#mod-uniqueness-comparison), [Equivariance](#mod-uniqueness-equivariance) | [Focusing.Main](#mod-focusing-main), [Singularity.VelocityHessian](#mod-singularity-velocityhessian) |
| <a name="mod-uniqueness-rotation"></a>[`Rotation`](../Landau/Uniqueness/Rotation.lean) | Orthogonal covariance of the Coulomb integrals | [Construction.Equation](#mod-construction-equation), [Kernel.Transport](#mod-kernel-transport) | [Singularity.TraceCurvature](#mod-singularity-tracecurvature), [Equivariance](#mod-uniqueness-equivariance) |
| <a name="mod-uniqueness-slab"></a>[`Slab`](../Landau/Uniqueness/Slab.lean) | Uniform bounds on a slab ending before focusing | [Hessian](#mod-uniqueness-hessian), [Interior](#mod-uniqueness-interior), [Data.Radial](#mod-data-radial) | [Collision](#mod-uniqueness-collision) |

[Back to groups](#groups)

Generated by [scripts/module_map.py](../scripts/module_map.py).
Run `scripts/module_map.py --write` to refresh this index.
