# Deviations from the manuscript

This log compares the formalisation with *Finite-time singularities for the Boltzmann equation in the periodic box: a kinetic focusing mechanism*
with SHA-256 `af699056705f8068a5e413969c618ca3e7fdd5c37d68b38788c5f67f11ffa076`.
The compared theorem is Theorem 1 (`theo:main`) with all its clauses
for one solution at each admissible amplitude.

## How to read an entry

Each entry has a stable identifier used in the [correspondence tables](CORRESPONDENCE.md).
**Paper** describes the statement or the proof in the manuscript.
**Lean** points to the formal version. A name without a namespace prefix
belongs to `BoltzmannBlowup.Torus`. **Effect** classifies the change. A
*different form* changes how a claim is expressed, a *different route*
changes how it is proved, and a *choice* fixes a convention or supplies
auxiliary infrastructure. *Stronger* indicates an additional conclusion or
a larger range. *Not formalised* marks context outside the mathematical
claims of Theorem 1. Statements without an entry follow the paper up to
the conventions in Part A. Equation numbers and labels refer to the
pinned revision of the manuscript.

- [A · Standing conventions and modelling choices](#standing-conventions)
- [B · Theorem 1](#headline)
- [C · Arguments by section](#arguments)
  - [§2.1 · The initial datum](#datum)
  - [§§2.2–2.3 · Counting translates and the gain term](#counting)
  - [§§2.4–2.5 · Positive iteration, conservation and uniqueness](#construction)
  - [§3 · Regularity before focusing](#regularity)
  - [§§4.1–4.4 · Fourier variables and the endpoints](#fourier)
  - [§4.5 · The leading spatial singularity](#leading)
  - [§5 · Global conservative continuation](#global)
- [D · Not formalised](#scope)
- [E · Additional results in Lean](#additional)

<a id="standing-conventions"></a>

## A · Standing conventions and modelling choices

<a id="a-torus"></a>

### A-Torus · Functions on 𝕋³ × ℝ³ (§1.1, `eq:boltz`, (1.1))

**Paper**

The equation is posed on 𝕋³ × ℝ³ with 𝕋³ = ℝ³/ℤ³ of volume one.

**Lean**

Positions are taken in `Vel`, Euclidean three-space. A function on
𝕋³ × ℝ³ is a function on ℝ³ × ℝ³ that is periodic in position for the
lattice ℤ³, embedded by `lat` (`Periodic` in [Defs](BoltzmannBlowup/Torus/Defs.lean)). Integrals over
𝕋³ are integrals over the unit cell `cell` = [0,1)³, and `phase` is the
product of Lebesgue measure on the cell with Lebesgue measure in velocity.
The mild equation is imposed on free lines in ℝ³ × ℝ³, which project to the
characteristics of the torus.

**Effect**

*choice*.
Periodicity is part of every solution class, and phase integrals of
periodic functions are invariant under the free shear
(`uniqueness_shear` in [Conservation/UniquenessTools](BoltzmannBlowup/Torus/Conservation/UniquenessTools.lean)).

<a id="a-kernel"></a>

### A-Kernel · The constant kernel and the collision operator (§1.1, `eq:boltz`, (1.1))

**Paper**

The kernel is constant, Q(g,h) = Q⁺(g,h) − gρ_h, and the angular measure is
surface measure divided by 4π.

**Lean**

`κ` in [Defs](BoltzmannBlowup/Torus/Defs.lean) is the whole-space kernel `Kernel.constant`. Since the
operator acts in velocity at fixed position, the library's `gain`, `loss`
and `collisionRhs` are used verbatim. With this kernel `loss` is the
density ρ (`loss_kappa` in [Construction/Iteration](BoltzmannBlowup/Torus/Construction/Iteration.lean)). The angular measure is the
probability measure of the library, see
[A-Kernel of the whole-space log](https://github.com/lukasniebel/Boltzmann_blowup/blob/focusing/DEVIATIONS.md#a-kernel).
The weights B, D and A in [Defs](BoltzmannBlowup/Torus/Defs.lean) are the library's `profile` and `width`
at γ = 0. The datum `datum d` is the lattice periodisation of the
whole-space datum.

**Effect**

*choice*.
All collision geometry, polar coordinates and changes of variables come
from the whole-space library.

<a id="a-fourier"></a>

### A-Fourier · Fourier coefficients and norms (Theorem 1, `theo:main`, (1.4)–(1.5); §4.1)

**Paper**

H^s is the inhomogeneous Sobolev space in (x,v). The norms in (1.4)–(1.5)
are the local C^{2,α}(U) norm and the mixed L²_v H^s_x norm. §4 uses
φ_k(η) = ∬ e^{−i(K_k·x+η·v)} g dx dv with K_k = 2πk.

**Lean**

`xCoeff` and `phaseCoeff` in [Statement](BoltzmannBlowup/Torus/Statement.lean) are the spatial and phase
Fourier coefficients on the cell with the character e^{−2πi(k·x+η·v)}.
`phaseSobolevSq s` is Σ_k ∫ (1 + 4π²(|k|² + |η|²))^s |phaseCoeff|² dη and
`mixedSobolevSq s` is Σ_k ∫ (1 + 4π²|k|²)^s |xCoeff|² dv. Both are squared
norms with values in [0,∞], so finiteness and divergence are literal.
`holderNorm α U g` is the sum of the suprema over U of |g|, ‖Dg‖ and
‖D²g‖ (operator norms of Fréchet derivatives) and the α-Hölder seminorm of
D²g on U with the Euclidean distance, also in [0,∞]. In §4 the Lean
coefficient `phi` follows the paper (no 2π in the velocity frequency).
`phaseCoeff_eq_phi` in [Fourier/Variables](BoltzmannBlowup/Torus/Fourier/Variables.lean) gives phaseCoeff g k η = φ_k(2πη).

**Effect**

*different form*.
The norms are equivalent to the usual ones on 𝕋³ × ℝ³. The constants of
the endpoint bounds refer to this normalisation.

<a id="a-mild"></a>

### A-Mild · Mild solutions (§1.1, after (1.2), `eq:data`)

**Paper**

A mild solution is absolutely continuous on compact time intervals along
almost all free characteristics, with gain and loss separately integrable
there, and satisfies the integrated equation. It is conservative if it
preserves mass, momentum and kinetic energy.

**Lean**

`MildLine d T f z` in [Defs](BoltzmannBlowup/Torus/Defs.lean) asks, on the line through z = (x,v), that
both velocity integrals exist at almost every time of [0,T], that the gain
and the product of f with the loss are integrable in time, and that the
integrated equation from the datum holds at every t ∈ [0,T].
`ConservativeMildOn d T f` asks for joint Borel measurability, periodicity,
nonnegativity on [0,T] × ℝ⁶, conservation at every t ∈ [0,T] and
`MildLine` on almost every line. The clause `lines` of `Solution` adds
`MildLine` on every line ([B-Solution](#b-solution)). `Conserved` states the momentum
coordinate by coordinate, each moment absolutely integrable over
`phase` and equal to its initial value.

**Effect**

*choice*.
The velocity integrals are asked for at almost every time only, since at
t = 1 the density of the solution is infinite at the lattice points.
Absolute continuity follows from the integrated equation with integrable
right-hand side.

<a id="a-exceptional"></a>

### A-Exceptional · The focusing time in the estimates (§§2.2–2.4, `eq:weights`, (2.2))

**Paper**

Estimates involving K = |1 − t|^{−1/3} are understood away from t = 1, and
the time integrals omit u = 1.

**Lean**

`plane_estimate`, `density_estimate`, `potential_estimate` in
[Construction/Counting](BoltzmannBlowup/Torus/Construction/Counting.lean) and `gain_estimate` in [Construction/GainBound](BoltzmannBlowup/Torus/Construction/GainBound.lean) assume t ∈ [0,2] with
t ≠ 1. At t = 1 the Lean definition gives `K 1 = 0` (`K_one` in
[Construction/Scalar](BoltzmannBlowup/Torus/Construction/Scalar.lean)). The time integrals are over closed intervals, and the single
time t = 1 is a null set.

**Effect**

*choice*.
`integral_K` and `integral_K_sq` give ∫₀² K = 3 and ∫₀² K² = 6.

<a id="headline"></a>

## B · Theorem 1

<a id="b1"></a>

### B1 · The threshold and the constants (Theorem 1, `theo:main`)

**Paper**

There is ε₀ > 0, computable from the proof, such that the conclusions
hold for every fixed 0 < ε ≤ ε₀, with sup f ≤ Cε. The numerical constant C
and the constants C_T are independent of ε.

**Lean**

`TorusTheorem` in [Statement](BoltzmannBlowup/Torus/Statement.lean) asserts ∃ ε₀ > 0, a constant C and a
function `C_T : ℝ → ℝ` such that for every 0 < d ≤ ε₀ the datum has
`DatumProperties d` and some f satisfies `Solution d C C_T f` and f ≤ C d
at all t ≥ 0. The amplitude ε of the paper is `d`. C bounds both sup f and
the C^{2,1/2} endpoint norm ([B-Endpoint](#b-endpoint)), and `C_T T` is the
constant of the profile bound on [0,T] ([B-Solution](#b-solution)).
`torusTheorem` in [Main](BoltzmannBlowup/Torus/Main.lean) takes the minimum of the thresholds and the maximum
of the sup and Hölder constants of the separate results, each chosen
before d (`global_continuation` in [Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean),
`slab_fourier_endpoints` in [Fourier/Endpoints](BoltzmannBlowup/Torus/Fourier/Endpoints.lean)).

**Effect**

*different form*.
The threshold is asserted to exist. Several of the thresholds are chosen
with `Classical.choose`, so the formal statement gives no numerical value
for ε₀; [D-Threshold](#d-threshold) records that its computability is not
formalised. The quantifier order ∃ C, ∃ C_T, ∀ d makes the constants
independent of d, as in the paper.

<a id="b-datum"></a>

### B-Datum · Properties of the datum (Theorem 1, `theo:main`, (1.2) `eq:data`)

**Paper**

The datum (1.2) is positive, real analytic, of finite energy and belongs
to H^{15/4}.

**Lean**

`DatumProperties d` in [Statement](BoltzmannBlowup/Torus/Statement.lean) lists strict positivity,
periodicity, `AnalyticOnNhd` on ℝ³ × ℝ³, integrability of |v|² f_in over
`phase` and finiteness of `phaseSobolevSq sStar` with `sStar` = 15/4.
`datum_properties` in [Datum/Properties](BoltzmannBlowup/Torus/Datum/Properties.lean) proves them for every d > 0.

**Effect**

*different form*.
Analyticity is stated on the covering space. No upper bound on d is needed.

<a id="b-solution"></a>

### B-Solution · The global solution (Theorem 1, `theo:main`)

**Paper**

The datum gives a global strictly positive conservative mild solution.
The equation holds in integrated form along every characteristic for all
times. The solution is continuous, has finite absolute entropy and belongs
to C([0,∞), L¹(V² dx dv)), with f ≤ C_T ε B(V) on [0,T] and
∫₀ᵀ ‖ρ_f(t)‖_∞ dt < ∞.

**Lean**

The structure `Solution d C C_T f` in [Statement](BoltzmannBlowup/Torus/Statement.lean) asks for the initial
value, periodicity, strict positivity at every t ≥ 0,
`ConservativeMildOn d T f` for every T ≥ 0, joint continuity on
[0,∞) × ℝ⁶, integrability of f log f over `phase` at every t ≥ 0, and
convergence of ∫ V²|f(t) − f(t₀)| to zero as t → t₀ within [0,∞). The
clause `lines` gives `MildLine d T f z` for every T ≥ 0 and every
z ∈ ℝ³ × ℝ³. The clause `profile` gives f ≤ C_T(T) d B(V) on [0,T], with
`C_T` a parameter of `Solution` fixed before d ([B1](#b1)). The clause
`densityL1` gives an integrable M on [0,T] with ρ_f(t,x) ≤ M(t) for every
t ∈ [0,T] with t ≠ 1. `global_continuation` in
[Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean) proves `lines` and `profile`. The profile
constants combine f ≤ 2dW on [0,2] with W ≤ C B(V) (`W_le_B`) and, after
time two, the Gronwall constants Γ(T₁) of `APrioriStatement`, which are
uniform in d (`apriori_weighted` in [Global/Weighted](BoltzmannBlowup/Torus/Global/Weighted.lean), `cauchy_from_two`).

**Effect**

*different form*.
At t = 1 the density is infinite at the lattice points, so the bound on
‖ρ_f(t)‖_∞ is imposed off this null set of times. The class
`ConservativeMildOn` asks for `MildLine` on almost every line only
([A-Mild](#a-mild)); the clause `lines` adds every line, see
[E-Lines](#e-lines).

<a id="b-unique"></a>

### B-Unique · Class of competitors (Theorem 1, `theo:main`; §2.5)

**Paper**

The solution is unique up to equality almost everywhere among nonnegative
conservative mild solutions.

**Lean**

The clause `unique` of `Solution` quantifies over every T and every g with
`ConservativeMildOn d T g` and gives f = g almost everywhere on
[0,T] × cell × ℝ³. `unique_of_density` in [Conservation/Uniqueness](BoltzmannBlowup/Torus/Conservation/Uniqueness.lean) proves this from
the density bound of the constructed solution alone.

**Effect**

*different form*.
Competitors are taken jointly Borel, periodic and pointwise nonnegative on
the slab, as the constructed solution is. Uniqueness holds on every finite
interval, also after focusing.

<a id="b-regular"></a>

### B-Regular · Regularity and the equation before focusing (Theorem 1, `theo:main`)

**Paper**

f ∈ C¹([0,1) × 𝕋³ × ℝ³). All derivatives in (x,v) through order eight are
continuous for 0 ≤ t < 1. The equation holds pointwise there and in
integrated form along every characteristic for all times.

**Lean**

The clause `c1` is `ContDiffOn ℝ 1` on [0,1) × ℝ⁶. The clause
`phaseDerivatives` asks that each slice is C⁸ and that every
`iteratedFDeriv ℝ j` with j ≤ 8 is jointly continuous on [0,1) × ℝ⁶. The
clause `pointwise` asks that s ↦ f(s, y + s v, v) has derivative
`collisionRhs κ f t (y + t v) v` within [0,∞) at every t ∈ [0,1).
The clause `collisions` asks that, at every t ∈ [0,1) and every (x,v), the
gain integrand `gainTerm κ (f t x) (f t x) v` is integrable for
`collisionMeasure` and the slice f(t,x,·) is integrable, so that both
integrals in `collisionRhs` converge absolutely and are not Mathlib's
value 0 for non-integrable functions. `conservation_slice_integrable` in
[Conservation/Energy](BoltzmannBlowup/Torus/Conservation/Energy.lean) proves it from f ≤ 2dW. The integrated equation on every
characteristic for all times is the clause `lines` of `Solution`
([B-Solution](#b-solution)).

**Effect**

*different form*.
Derivatives at t = 0 are one-sided, since the solution is not defined at
negative times. As in the paper, no time derivatives beyond the first are
claimed. The clause `collisions` makes explicit the convergence of the
collision integrals that the paper's pointwise equation presupposes.

<a id="b-sobolev-continuity"></a>

### B-Hs · Continuity in H^{15/4} (Theorem 1, `theo:main`)

**Paper**

f ∈ C([0,2], H^{15/4}).

**Lean**

The clause `sobolevContinuous` asks that `phaseSobolevSq sStar (f t)` is
finite for t ∈ [0,2] and that `phaseSobolevSq sStar (f t − f t₀)` tends to
zero as t → t₀ within [0,2].

**Effect**

*different form*.
The squared norm of the difference expresses continuity in the norm.

<a id="b-sing"></a>

### B-Sing · The limits (1.3) (Theorem 1, `eq:sing`)

**Paper**

ρ_f(t,0) → +∞ and ∂_t f(t,0,0) → −∞ as t ↑ 1.

**Lean**

The clause `breakdown` gives `Tendsto (fun t => ρ f t 0) (𝓝[<] 1) atTop`
and `Tendsto (fun t => deriv (fun s => f s 0 0) t) (𝓝[<] 1) atBot`.
`focusing_through_one` in [Construction/Core](BoltzmannBlowup/Torus/Construction/Core.lean) and `slab_density_atTop` in
[Construction/SlabFacts](BoltzmannBlowup/Torus/Construction/SlabFacts.lean) give the first limit, and `collisionRhs_origin_atBot` in
[Construction/Breakdown](BoltzmannBlowup/Torus/Construction/Breakdown.lean) the second.

**Effect**

*different form*.
The density is the real integral of the velocity slice, which is
integrable for t < 1. The time derivative is the two-sided derivative at
fixed x = 0 and v = 0.

<a id="b-holder"></a>

### B-Holder · Loss of C^{2,α} regularity (Theorem 1, `eq:holder`, (1.4))

**Paper**

For every neighbourhood U of 0 in 𝕋³ and 1/2 < α < 1,
‖f(t,·,0)‖_{C^{2,α}(U)} → ∞ as t ↑ 1. The norm is finite at earlier times
and infinite at t = 1.

**Lean**

The clause `holder` quantifies over open U ⊆ ℝ³ with 0 ∈ U and gives
`Tendsto` to ⊤ along `𝓝[<] 1`, finiteness for t ∈ [0,1) and the value ⊤ at
t = 1, for `holderNorm α U` of x ↦ f(t,x,0). `slab_losses` in
[Losses/Assembly](BoltzmannBlowup/Torus/Losses/Assembly.lean) proves the three assertions.

**Effect**

*different form*.
Neighbourhoods are taken in the covering space. Since f is periodic, this
includes all lifts of neighbourhoods in 𝕋³.

<a id="b-sobolev"></a>

### B-Sobolev · Loss of mixed Sobolev regularity (Theorem 1, `eq:sob`, (1.5))

**Paper**

For every smooth compactly supported χ equal to one near (0,0) and
4 < s ≤ 8, ‖χf(t)‖_{L²_v H^s_x} → ∞ as t ↑ 1. The norm is finite at
earlier times. At t = 1 it is infinite for all s > 4.

**Lean**

`Cutoff χ` in [Statement](BoltzmannBlowup/Torus/Statement.lean) asks for a smooth function on ℝ³ × ℝ³ that is
ℤ³-periodic in x, vanishes for |v| > R and equals one for |x|, |v| < r.
The clause `sobolev` gives, for 4 < s ≤ 8, the limit ⊤ along `𝓝[<] 1`
and finiteness on [0,1) of `mixedSobolevSq s (χ f(t))`, and the value ⊤
at t = 1 for every s > 4.

**Effect**

*different form*.
A cutoff on 𝕋³ × ℝ³ is a periodic function on ℝ³ × ℝ³. Compact support
is required in velocity only.

<a id="b-endpoint"></a>

### B-Endpoint · The endpoint bounds (Theorem 1, `theo:main`)

**Paper**

sup_{0≤t≤2} sup_v ‖f(t,·,v)‖_{C^{2,1/2}(𝕋³)} ≲ ε and χf ∈ C([0,2], H⁴).

**Lean**

The clause `holderEndpoint` gives, for t ∈ [0,2] and all v,
`ContDiff ℝ 2` of x ↦ f(t,x,v) and
`holderNorm (1/2) univ (f(t,·,v)) ≤ C d`, with the constant C of
`Solution d C C_T f` fixed before d ([B1](#b1)). The clause
`sobolevEndpoint` gives finiteness of `phaseSobolevSq 4 (χ f(t))` on [0,2]
and convergence of `phaseSobolevSq 4 (χ (f(t) − f(t₀)))` to zero.
`slab_fourier_endpoints` in [Fourier/Endpoints](BoltzmannBlowup/Torus/Fourier/Endpoints.lean) proves both, with the Hölder
constant chosen before d; `endpoint_holder_of_coeff` in
[Fourier/HolderEndpoint](BoltzmannBlowup/Torus/Fourier/HolderEndpoint.lean) gives the C² regularity and the bound.

**Effect**

*different form*.
The Hölder norm is taken over all of ℝ³, which for periodic functions is
the norm on 𝕋³. Since `holderNorm` is built from `fderiv`, which is 0 at
points of non-differentiability, the C² regularity of each slice is stated
separately. The H⁴ norm is the full norm in (x,v).

<a id="b-challenge"></a>

### B-Challenge · The standalone statement (Theorem 1, `theo:main`)

**Paper**

Theorem 1.

**Lean**

`BoltzmannBlowupTorusChallenge.periodic_focusing` in
[Challenge.lean](Challenge.lean) states every clause of `TorusTheorem`
in one conjunction, with definitions that import only Mathlib. The
datum, B, D, the collision operator, the mild class, the cutoffs and the
norms are written out there. `torus_challenge_statement` in
[TorusChallenge/Main](BoltzmannBlowup/TorusChallenge/Main.lean) identifies
these definitions with those of the library and proves the statement from
`torusTheorem`. [Solution.lean](Solution.lean) applies it.
As in `TorusTheorem`, it quantifies ∃ ε₀ > 0, ∃ C, ∃ C_T : ℝ → ℝ before
the amplitude d, and its conjunction contains `MildLine d T f y v` for
every T ≥ 0 and every (y,v), `FiniteCollision (f t x) v` for t ∈ [0,1)
and all (x,v), the profile bound f ≤ C_T(T) d B(V) on [0,T], and, for
t ∈ [0,2] and all v, `ContDiff ℝ 2` of x ↦ f(t,x,v) together with
`holderNorm (1/2) univ (f(t,·,v)) ≤ C d`.

**Effect**

*different form*.
The Comparator target is self-contained. The proposition is the same as
`TorusTheorem`.

<a id="arguments"></a>

## C · Arguments by section

<a id="datum"></a>

### §2.1 · The initial datum

<a id="c2-1a"></a>

#### C2.1a · Analyticity of the lattice sum (§2.1)

**Paper**

The series converges normally in a complex neighbourhood of every real
point, with local branches of A(V) of positive real part.

**Lean**

`datum_analyticOnNhd` in [Datum/Analytic](BoltzmannBlowup/Torus/Datum/Analytic.lean) writes the datum as
ε B(V) e^{−A|y|²} G(A, Ay) with y = x + v and
G(c,w) = Σ_k exp(2⟨w,k⟩ − c|k|²). Each term is the exponential of a
continuous linear functional with an explicit power series. The norms of
the coefficients are summable over (k,n) on a small ball, so the sum is a
power series.

**Effect**

*different route*.
No complex extension is used.

<a id="c2-1b"></a>

#### C2.1b · The H^{15/4} norm of the datum (§2.1, `eq:gauss`, (2.1))

**Paper**

The ℓ²_s norm of the coefficients (2.1) is comparable to
ε² B² D^{2s−3}. Velocity derivatives cost a polynomial in D|Y − k|, and
Plancherel's identity with the bounded shear gives H^{15/4}.

**Lean**

`xCoeff_datum` in [Datum/Properties](BoltzmannBlowup/Torus/Datum/Properties.lean) computes the spatial coefficients
ε B(V)(π/A(V))^{3/2} e^{−π²|k|²/A(V)} e^{2πik·v}. `datum_phaseSobolev`
splits the weight as (1 + |k|²)^s (1 + |ζ|²)^s. Four velocity derivatives
of the amplitude (`amp_deriv_le` in [Datum/Symbol](BoltzmannBlowup/Torus/Datum/Symbol.lean)) control the
ζ-part by Plancherel. The lattice sum Σ_k (1 + |k|²)^s e^{−π²|k|²/A} ≲
A^{s+3/2} leaves the radial integrand V^{−3} L^{−129/80}.

**Effect**

*different route*.
The derivatives fall on the amplitude after the explicit Fourier
transform in x, not on the Gaussians in physical space.

<a id="counting"></a>

### §§2.2–2.3 · Counting translates and the gain term

<a id="c2-2a"></a>

#### C2.2a · Counting with Gaussian weights (§2.2, `eq:count` (2.3), `eq:plane` (2.4))

**Paper**

The image of the plane under u ↦ x + τu is covered by unit balls, and the
lattice centres near each ball are counted.

**Lean**

`plane_estimate` in [Construction/Counting](BoltzmannBlowup/Torus/Construction/Counting.lean) bounds the integral of W over the
intersection of a translated two-dimensional subspace with the shell
Σ_R by C K R^{−1−δ}. The ball of radius 2R is dominated by a Gaussian.
The product of two Gaussians on a subspace is bounded by a Gaussian in
the distance of their centres. The resulting lattice sum with a small
exponent is compared with an integral by tiling with unit cells
(`gaussSum_le_small`). `density_estimate` and `potential_estimate` give the
other two bounds of (2.4).

**Effect**

*different route*.
The three-dimensional case of (2.3) enters through the density estimate.

<a id="c2-2b"></a>

#### C2.2b · Plane estimates away from the focus (§3.1 and §5.1)

**Paper**

Taking a ≥ 1 − S in (2.3) gives the plane estimate for W_* before time S,
and (2.4) holds with K = 1 for t ≥ 2.

**Lean**

`planeStar_plane` in [Regularity/PlaneStar](BoltzmannBlowup/Torus/Regularity/PlaneStar.lean) and `localPlane_plane_late` in
[Global/LocalPlane](BoltzmannBlowup/Torus/Global/LocalPlane.lean) prove these estimates directly. They count lattice
points near the image plane with an anisotropic Gaussian sum, compared
with an integral in cylindrical coordinates (`localPlane_aniso_sum`).

**Effect**

*different route*.
The constants are uniform in t ∈ [0,S] and in t ≥ 2 respectively.

<a id="c2-3a"></a>

#### C2.3a · Carleman's representation (§2.3, `eq:carl`, (2.5))

**Paper**

The law of v′ for fixed v ≠ w is δ₀((u − v)·(u − w)) du/(π|v − w|), and
coarea in y gives (2.5).

**Lean**

`carleman` in [Construction/Carleman](BoltzmannBlowup/Torus/Construction/Carleman.lean) proves (2.5) for nonnegative measurable
integrands in the outgoing offsets. The proof exchanges the outgoing
velocities with the antipodal map and applies the library's
fixed-direction change of variables (`lintegral_postW_fixed`). For a fixed
second offset the scattering direction on an open hemisphere is mapped to
the plane by the central projection.

**Effect**

*different route*.
No delta measure or coarea formula is used.

<a id="construction"></a>

### §§2.4–2.5 · Positive iteration, conservation and uniqueness

<a id="c2-4a"></a>

#### C2.4a · Iteration in a transported weight (§2.4, `eq:map` (2.7), `eq:sandwich` (2.8))

**Paper**

The map (2.7) contracts on the nonnegative Borel functions with
sup(h/W) ≤ 2ε, and iteration from zero gives a fixed point with (2.8).

**Lean**

[Construction/Iteration](BoltzmannBlowup/Torus/Construction/Iteration.lean) runs the positive iteration for any positive transported
weight satisfying two line estimates on [0,2] (`LineWeight`), with the
slab map set to zero outside [0,2]. `slabSol d` in [Construction/Slab](BoltzmannBlowup/Torus/Construction/Slab.lean) is the
pointwise limit of the Picard iterates. `slabSol_spec` gives the fixed
point, periodicity and the sandwich (2.8). [Conservation/Continuity](BoltzmannBlowup/Torus/Conservation/Continuity.lean) proves that the
iterates are continuous on [0,2] × ℝ⁶ and converge uniformly.

**Effect**

*choice*.
The construction is carried out on [0,2]. [§5](#global) continues the
same function.

<a id="c2-5a"></a>

#### C2.5a · Energy and conservation (§2.5)

**Paper**

The energies A_n of the positive iterates satisfy
A_{n+1} ≤ A₁ + CεA_n, and the collision identities for 1, v, |v|² give
conservation through the focus.

**Lean**

`conservation_sol_energy` in [Conservation/Energy](BoltzmannBlowup/Torus/Conservation/Energy.lean) bounds the energies
sup_t ∬ V² fⁿ(t) of the iterates. `slab_conservation` in [Conservation/Laws](BoltzmannBlowup/Torus/Conservation/Laws.lean)
integrates the mild equation over phase space with the free shear on the
torus. It uses the nonnegative invariants 1, V² and V² + v_i, and recovers
momentum by subtraction.

**Effect**

*choice*.
Nonnegative invariants allow Tonelli's theorem throughout.

<a id="c2-5b"></a>

#### C2.5b · Entropy (§2.5)

**Paper**

|log f| ≤ C_ε V², so the entropy is absolutely convergent, and
∬ f log f is non-increasing.

**Lean**

`slab_log_bound` and `slab_entropy` in [Conservation/Entropy](BoltzmannBlowup/Torus/Conservation/Entropy.lean) prove the bound, the
integrability and ∬ f(t) log f(t) ≤ ∬ f_in log f_in on [0,2].
`entropy_H_theorem` in [Conservation/EntropyExchange](BoltzmannBlowup/Torus/Conservation/EntropyExchange.lean) proves ∫ (1 + log h) Q(h,h) dv ≤ 0
with a measure-preserving involution of ℝ³ × ℝ³ × 𝕊². [Conservation/EntropyChain](BoltzmannBlowup/Torus/Conservation/EntropyChain.lean)
gives the chain rule for u log u along an integrated equation.

**Effect**

*different form*.
Theorem 1 records finite absolute entropy. The inequality against the
initial value is proved and used in §5.

<a id="c2-5c"></a>

#### C2.5c · Uniqueness (§2.5)

**Paper**

Lu's argument gives ‖a₊(t)‖₁ ≤ 2∫₀ᵗ ‖ρ_f(u)‖_∞ ‖a₊(u)‖₁ du and
Gronwall's lemma concludes.

**Lean**

`unique_of_density` in [Conservation/Uniqueness](BoltzmannBlowup/Torus/Conservation/Uniqueness.lean) assumes a density majorant of f
integrable in time. The comparison inequality on almost every line is the
library's `Comparison.positive_rhs_le`. For the constant kernel
∫ Q⁺(h,h) dv = ρ_h² (`uniqueness_gain_lintegral` in [Conservation/UniquenessTools](BoltzmannBlowup/Torus/Conservation/UniquenessTools.lean)).
Gronwall's lemma is proved in extended nonnegative reals (`uniqueness_gronwall`).

**Effect**

*different form*.
The argument applies on every [0,T], including intervals through the focus.

<a id="regularity"></a>

### §3 · Regularity before focusing

<a id="c3a"></a>

#### C3a · Moving frame and weighted jets (§§3.1–3.2, `eq:density`, (3.1))

**Paper**

With Z = ∇_v − τ∇_x the norm N_k(h) weights ∂_x^α Z^λ h by D(V)^{|α|} W_*.
Position derivatives of the density are integrals of Z derivatives.

**Lean**

`jetNorm h t` in [Regularity/Jet](BoltzmannBlowup/Torus/Regularity/Jet.lean) is the maximum over orders j ≤ 8 of the
operator norm of the j-th derivative of the moving-frame function, with
the position directions rescaled by D(V)⁻¹, divided by W_*. `volt_norm k`
in [Regularity/JetNorm](BoltzmannBlowup/Torus/Regularity/JetNorm.lean) is the version at order ≤ k.
`jet_domination` bounds the ordinary Fréchet derivatives on [0,2] × B_r.
[Regularity/Density](BoltzmannBlowup/Torus/Regularity/Density.lean) writes ρ_g(t,x) = ∫ g(t, x, w − x/τ) dw, so
position derivatives of the density are pure Z derivatives.

**Effect**

*different form*.
Up to constants depending on the order, `jetNorm` is N₈ and `volt_norm k`
is N_k. Only orders through eight are treated.

<a id="c3b"></a>

#### C3b · The derivative estimate (3.2) (§3.2, `eq:dergain`)

**Paper**

After a smooth truncation in |g|/M and a split at |g|/V between 8 and 16,
the distant part uses (2.5) with u = v + z fixed, a local orthonormal
frame on (u − v)^⊥ and a partition of unity on the sphere.

**Lean**

The gain is truncated in the relative velocity (`gainRegCut`, `gainRegTrunc` in
[Regularity/DistantGain](BoltzmannBlowup/Torus/Regularity/DistantGain.lean)) and split at |q|/V ∈ [8,16]
(`gainDeriv_part_split` in [Regularity/GainNear](BoltzmannBlowup/Torus/Regularity/GainNear.lean)). For the distant part
[Regularity/CarlemanFastRep](BoltzmannBlowup/Torus/Regularity/CarlemanFastRep.lean) writes (2.5) with the faster outgoing velocity as
variable. The plane of the slower offset is parametrised by a fixed plane
through explicit rotations R(a,b). In the scaled variables the kernel,
the partition between the offsets and the slower offset are smooth
functions on a compact set ([Regularity/CarlemanGeometry](BoltzmannBlowup/Torus/Regularity/CarlemanGeometry.lean)). Dyadic pieces in the
faster velocity are bounded by 2^{−k/6} ([Regularity/CarlemanDyadic](BoltzmannBlowup/Torus/Regularity/CarlemanDyadic.lean)) through
the counting estimate `carleman_count_tail`. `gainReg_core_cauchy` gives
uniform Cauchy bounds for the derivatives of the truncations, and
`gainDeriv_trunc_bound` in [Regularity/GainDerivative](BoltzmannBlowup/Torus/Regularity/GainDerivative.lean) gives (3.2) uniformly in the
truncation.

**Effect**

*different route*.
Explicit rotations replace charts on the sphere. The bilinear estimate
follows by polarisation from the quadratic one.

<a id="c3c"></a>

#### C3c · Convergence and the time derivative (§3.3)

**Paper**

The Volterra inequalities give factorial summability of the differences,
hence locally uniform convergence of the phase derivatives. The equation
along characteristics supplies a continuous time derivative.

**Lean**

`signedIter_jet_volterra` in [Regularity/Volterra](BoltzmannBlowup/Torus/Regularity/Volterra.lean) proves the two Volterra
inequalities, and `volterra_factorial` the factorial bound.
`slab_limit_regular` in [Regularity/Limit](BoltzmannBlowup/Torus/Regularity/Limit.lean) passes C⁸ regularity with
jointly continuous derivatives to the limit. `slab_phase_smooth` in
[Regularity/BeforeFocus](BoltzmannBlowup/Torus/Regularity/BeforeFocus.lean) concludes. `contDiffOn_one_of_characteristic` in
[Conservation/CharDerivative](BoltzmannBlowup/Torus/Conservation/CharDerivative.lean) combines phase C¹ regularity with the continuous
derivative along characteristics to give C¹ in (t,x,v).

**Effect**

*different form*.
The remark that pure Z derivatives of every order converge, and the
smoothness of the density in space, are not used and not formalised.

<a id="c3d"></a>

#### C3d · The sign at zero velocity (§3.4, `eq:sing`, (1.3))

**Paper**

The gain at zero velocity is O(ε²). For 2 ≤ |w| ≤ τ^{−1/2} the central
Gaussian at x = 0 is bounded below, so ρ_f(t,0) ≳ ε∫ dr/(r (log r)^q) → ∞.

**Lean**

The periodic datum dominates its term k = 0, the whole-space datum at
γ = 0 (`wholeSpace_le_datum` in [Construction/Origin](BoltzmannBlowup/Torus/Construction/Origin.lean)). `density_tendsto_atTop`
transfers the divergence of the free whole-space density from the library
to any solution bounded below by a multiple of the free flow. The gain
bound uses W ≤ C V^{−3} (`W_le_cubic` in [Construction/Breakdown](BoltzmannBlowup/Torus/Construction/Breakdown.lean)) and the
one-dimensional integral `origin_integral` in [Construction/Scalar](BoltzmannBlowup/Torus/Construction/Scalar.lean).

**Effect**

*different route*.
The divergence is inherited from the critical tail argument of the
whole-space library.

<a id="fourier"></a>

### §§4.1–4.4 · Fourier variables and the endpoints

<a id="c4a"></a>

#### C4a · Majorants of the moving coefficients (§4.1, `eq:four`, (4.3))

**Paper**

The four bounds (4.3) are stated for
Φ_k(ζ) = sup_{0≤t≤2} |φ_k(t, ζ + τK_k)|.

**Lean**

[Fourier/Variables](BoltzmannBlowup/Torus/Fourier/Variables.lean) works with measurable majorants of the moving coefficients
`psi` (`Dominates`). `MajorantBounds` states (4.3) for a majorant, and
`FourierBounds M g` asserts that some majorant of the coefficients of g
satisfies (4.3) with constant M. `slab_fourierBounds` in
[Fourier/Estimates](BoltzmannBlowup/Torus/Fourier/Estimates.lean) proves this for f/d with M independent of d.

**Effect**

*different form*.
Majorants avoid the measurability of the supremum over t.

<a id="c4b"></a>

#### C4b · Bobylev's formula (§4.1, `eq:bob`, (4.1))

**Paper**

Exchanging relative directions and comparing two spherical averages
gives (4.1), used in integrated form.

**Lean**

`fourierBobylev_core` in [Fourier/BobylevSlice](BoltzmannBlowup/Torus/Fourier/BobylevSlice.lean) proves the identity for one time slice
whose velocity mass is square integrable on the cell, with the L¹ bound
∬ |Q(h,h)| ≤ 2∫ ρ² (`fourierBobylevQ_lintegral_le`). [Fourier/BobylevSphere](BoltzmannBlowup/Torus/Fourier/BobylevSphere.lean) uses
centre and relative coordinates and exchanges r with |r|σ in polar
coordinates. `psi_source` in [Fourier/BobylevInput](BoltzmannBlowup/Torus/Fourier/BobylevInput.lean) gives the integrated
form along free lines.

**Effect**

*different form*.
The slice identity needs no periodicity, only square integrable velocity
mass.

<a id="c4c"></a>

#### C4c · The free term (§4.1, `eq:initfour`, (4.4))

**Paper**

A dyadic partition in v and integration by parts give (4.4) for every N.

**Lean**

`free_decay` in [Fourier/Free](BoltzmannBlowup/Torus/Fourier/Free.lean) proves (4.4) with N = 6. The moving
coefficient of the free solution does not depend on t. Six integrations
by parts and the symbol bounds of [Fourier/FreeSymbol](BoltzmannBlowup/Torus/Fourier/FreeSymbol.lean) give the decay.

**Effect**

*different form*.
Only N = 6 is used, for (4.3) and in §4.5.

<a id="c4d"></a>

#### C4d · Lines and planes in frequency space (§4.3, `eq:time`, (4.6))

**Paper**

The angular average is expressed with η⁺ = Π_ω η, η⁻ = P_ω η and measure
2|η̂·ω| dω̄. Powers 1/5 and 4/5 of two plane bounds give the volume
estimate with a strict improvement over d_k.

**Lean**

`reflection_scattering_le` in [Fourier/Reflection](BoltzmannBlowup/Torus/Fourier/Reflection.lean) proves only the inequality
∫ G dσ̄ ≤ 2 ∫ G ∘ T dω̄ for the reflection T ω = e − 2(e·ω)ω, through a
homogeneous extension of T with Jacobian of modulus at most 4. The
estimates (4.3) for the source (`bilinear_lines` in [Fourier/LinesInput](BoltzmannBlowup/Torus/Fourier/LinesInput.lean))
interpolate with powers 1/4 and 3/4. The improved volume estimate
`volGain_gain_volume` in [Losses/VolumeGain](BoltzmannBlowup/Torus/Losses/VolumeGain.lean) uses 1/5 and 4/5. The bounds close on
the signed iterates and pass to the limit by dominated convergence and
Fatou's lemma (`fourierBounds_of_tendsto` in [Fourier/Estimates](BoltzmannBlowup/Torus/Fourier/Estimates.lean)).

**Effect**

*different route*.
An inequality suffices for the angular representation.

<a id="c4e"></a>

#### C4e · Continuity in H^{15/4} (§4.4)

**Paper**

Dominated convergence in the moving frame and strong continuity of the
shear give continuity in H^{15/4} on [0,2].

**Lean**

[Fourier/SobolevContinuity](BoltzmannBlowup/Torus/Fourier/SobolevContinuity.lean) proves continuity of the slices in L¹(𝕋³ × ℝ³),
hence continuity in t of every phase coefficient. The weighted
coefficients of a fixed mode are dominated uniformly in time by (4.3).
Dominated convergence for the lattice sum concludes, with the summable
bounds of [Fourier/Sobolev](BoltzmannBlowup/Torus/Fourier/Sobolev.lean).

**Effect**

*different route*.
Continuity of each coefficient replaces strong continuity of the shear.

<a id="c4f"></a>

#### C4f · The endpoints (§4.4)

**Paper**

Velocity Fourier inversion gives |g_k(t,v)| ≲ d_k. The sum
Σ_k |k|² min(1, h|k|) d_k ≲ h^{1/2} L(1/h)^{−67/80} bounds the modulus of
D²g. Spatial and Z derivatives through order four give χf ∈ C([0,2], H⁴).

**Lean**

`xCoeff_bound_of_fourierBounds` in [Fourier/Inversion](BoltzmannBlowup/Torus/Fourier/Inversion.lean) gives the
coefficient bound. `endpoint_holder_of_coeff` in [Fourier/HolderEndpoint](BoltzmannBlowup/Torus/Fourier/HolderEndpoint.lean)
differentiates the Fourier series twice term by term, concludes that the
slice is C² and proves the Hölder bound from Σ_k n_k^{−7/2} min(1, h n_k) ≲ h^{1/2}
(`endpoint_lattice_holder` in [Fourier/HolderLattice](BoltzmannBlowup/Torus/Fourier/HolderLattice.lean), by Gaussian
subordination). For H⁴, [Fourier/CutoffProduct](BoltzmannBlowup/Torus/Fourier/CutoffProduct.lean) writes the coefficients of χf
as convolutions with the coefficients of χ, and [Fourier/CutoffTail](BoltzmannBlowup/Torus/Fourier/CutoffTail.lean) bounds
them by Young's inequality on ℤ³ × ℝ³ with a tail bound independent of
the slice.

**Effect**

*different route*.
The logarithmic factor in the Hölder modulus is not needed for the
endpoint bound.

<a id="leading"></a>

### §4.5 · The leading spatial singularity

<a id="c4g"></a>

#### C4g · The slice bound (§4.5, `eq:slice`, (4.8))

**Paper**

Extending the r integral to infinity and one-dimensional Fourier
inversion give Re J_j(1,v) as half a plane integral of F_j, which is
≳ d_j.

**Lean**

`lossSlice_main` in [Losses/Slice](BoltzmannBlowup/Torus/Losses/Slice.lean) proves Re J_j(1,v) ≥ c d_j for |v| ≤ 1 and
large |j|. A Gaussian regularisation e^{−εr²} with ε = |K_j|²/4 replaces
Fourier inversion (`lossSlice_gauss_G`). The truncation error is
O(b_j / R_j²) (`lossSlice_trunc`), and the regularised integral localises to
a slab of unit width about the plane (`lossSlice_plane_lower`).

**Effect**

*different route*.
The lower bound is (c − C n_j/R_j) d_j.

<a id="c4h"></a>

#### C4h · The sign of the leading coefficient (§4.5, `eq:leading` (4.7), `eq:sign` (4.9))

**Paper**

For N ≤ |k| ≤ 2N, |v| ≤ 1 and 0 ≤ τ ≤ c₀N^{−5/2}L(N)^{1/16} the real part
of e^{−iτK_k·v} f_k(t,v) is at most −c₁ε²d_k.

**Lean**

`leadSign_expansion` in [Losses/SignExpansion](BoltzmannBlowup/Torus/Losses/SignExpansion.lean) proves (4.7). [Losses/Sign](BoltzmannBlowup/Torus/Losses/Sign.lean)
proves the sign for each mode with |k| ≥ K₀ and
0 ≤ 1 − t ≤ c₀|k|^{−5/2}L(|k|)^{1/16}. Terms with 0 < |p| < |k|/2 have
nonnegative real part, the term p = 0 gives the main contribution and
terms with |p| ≥ |k|/2 are Gaussian in |k|.

**Effect**

*different form*.
The condition on the time is stated per mode.

<a id="c4i"></a>

#### C4i · Localisation by a fourth difference (§4.5, `eq:rate`, (4.10))

**Paper**

Summing (4.9) against ψ(k/N) evaluates a multiplier whose kernel has
vanishing moments. Subtracting a Taylor polynomial gives the Hölder rate
N^{α−1/2}, and Cauchy–Schwarz the rate N^{s−4} for ‖χf‖_{L²_v H^s_x}. For
t < 1 one takes N a small multiple of τ^{−2/5}L(1/τ)^{1/40}.

**Lean**

[Losses/Base](BoltzmannBlowup/Torus/Losses/Base.lean) uses the centred fourth difference of step h_N = e₀/(8N).
Its symbol 16 sin⁴(πk₀/(8N)) (`loss_char_fourth`) is nonnegative and at
least 1/16 on the box N ≤ k_i ≤ 2N. Summing the sign over
K₀ ≤ |k| ≤ 4N² gives −Δ⁴f ≳ N^{−5/2}L(N)^{−67/80}
(`loss_stencil_lower`). At v = 0 the fourth difference is at most
32 [D²f]_α |h|^{2+α} by Taylor's formula on a segment in U
(`loss_fourth_le_holder` in [Losses/Holder](BoltzmannBlowup/Torus/Losses/Holder.lean)). For small |v| it does not
see χ, and Cauchy–Schwarz gives the Sobolev rate for 4 < s ≤ 5. Larger s
follow by monotonicity of the norm in s. The rates hold for t < 1 once
1 − t ≲ N^{−5}, and at t = 1 for all large N ([Losses/Leading](BoltzmannBlowup/Torus/Losses/Leading.lean)). Finiteness
before the focus follows from C⁸ regularity (`loss_holderNorm_lt_top`).

**Effect**

*different route*.
The difference kernel is local, so no moment condition or Poisson
summation is needed. In terms of 1 − t the rates are weaker than with
N ≍ τ^{−2/5}, but they give the limits in (1.4) and (1.5) and the
infinite values at t = 1.

<a id="global"></a>

### §5 · Global conservative continuation

<a id="c5a"></a>

#### C5a · Local extension (§5.1)

**Paper**

The signed integral map contracts in the maximum of the weighted
supremum norm and the weighted Fourier norm on intervals of length h,
with bilinear bound Cε√h.

**Lean**

[Global/LocalCore](BoltzmannBlowup/Torus/Global/LocalCore.lean) reduces the local problem on [t₀, t₀ + 2l] to the
abstract iteration on [0,2] by the scaling g(s,y,v) = l f(t₀ + ls, ly, v)
of (1.1). The rescaled amplitude lAε is small for small l. The Fourier
bound is propagated along the signed iterates of the rescaled problem
with `bilinear_sup` on [t₀, t₀ + 2l] ([Global/LocalFourier](BoltzmannBlowup/Torus/Global/LocalFourier.lean)).
`local_cauchy_proof` in [Global/Local](BoltzmannBlowup/Torus/Global/Local.lean) collects continuity, conservation,
the entropy inequality and the bounds.

**Effect**

*different route*.
The physical weight and the Fourier bound are handled by separate
iterations of the same solution.

<a id="c5b"></a>

#### C5b · The continuation argument (§5.1 and §5.3)

**Paper**

The running supremum of the Fourier norm is continuous. If the maximal
time were finite, the Gronwall bounds would give a uniform lifespan near
it, a contradiction.

**Lean**

`cauchy_from_two` in [Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean) solves the problem from time two by a
recursion over time steps of uniform length (`exists_chain`). The a
priori bound is a bootstrap by induction over these steps (`apriori_bootstrap`
in [Global/APriori](BoltzmannBlowup/Torus/Global/APriori.lean)). `global_continuation` glues the continuation to the
solution on [0,2]. Both choose the sup constant and the profile constants
before d (the parameter `P` of `ContinuationFrom`).

**Effect**

*different route*.
No maximal time or continuity of the running supremum is used.

<a id="c5c"></a>

#### C5c · The Gronwall bounds (§5.1)

**Paper**

With A_B = sup(g/B), Q⁺(g,g) ≲ A_B B(V)‖ρ_g‖_∞, and Gronwall's lemma bounds
A_B and then A_W = sup(g/W).

**Lean**

`gronwall_gain_b` in [Global/WeightedGain](BoltzmannBlowup/Torus/Global/WeightedGain.lean) proves
Q⁺(g,g)(v) ≲ αρ⟨v⟩^{−3} for g ≤ α⟨u⟩^{−3}, and `gronwall_gain_W` the bound
by P(v). [Global/Weighted](BoltzmannBlowup/Torus/Global/Weighted.lean) applies Gronwall's lemma along free lines to
sup g⟨v⟩³ and then to sup g/W; `apriori_weighted` gives the constant Γ(T₁)
uniformly in d ≤ ε. The density bound for t ≥ 2 comes from
|φ_k(t,0)| ≤ N⟨k⟩^{−6} ([Global/WeightedDensity](BoltzmannBlowup/Torus/Global/WeightedDensity.lean)).

**Effect**

*different form*.
The first weight is V^{−3} instead of B(V).

<a id="c5d"></a>

#### C5d · The spatial average (§5.2)

**Paper**

The characteristic function satisfies |φ₀(η)| ≤ θm for |η| ≥ 1. The set
where cos(η·v − λ) > 1 − δ′ in a velocity ball has volume O(√δ′) by
slicing parallel to η.

**Lean**

`apriori_char_fn` in [Global/CharFunction](BoltzmannBlowup/Torus/Global/CharFunction.lean) proves the bound with θ < 1 independent of
time and amplitude. `char_volume_le` bounds the volume of the thin set by
|B_{R+2π}|/N using N disjoint translates along η. [Global/APriori](BoltzmannBlowup/Torus/Global/APriori.lean) absorbs at a
small exponent and then at exponent six.

**Effect**

*different route*.
Disjoint translates replace the slicing argument.

<a id="c5e"></a>

#### C5e · The uniform bound (§5.3)

**Paper**

Fourier inversion gives ‖Q⁺(g,g)(t)‖_∞ ≲ 1 + H₁(t) for almost every t,
pointwise by continuity off the focus, and the density is bounded by
summation.

**Lean**

[Global/DensityMass](BoltzmannBlowup/Torus/Global/DensityMass.lean) bounds the density below by m − CN/(t − 1)⁶ through the
continuous damped densities ∫ g(x,w) e^{−|w|²/4b} dw, since the density
need not be continuous. [Global/GainInversion](BoltzmannBlowup/Torus/Global/GainInversion.lean) bounds the gain at every point:
it is lower semicontinuous, hence dominated by the limit of its Gaussian
averages in velocity, whose Fourier series converge. The time integrals
over the half-line are in [Global/BilinearHalfLine](BoltzmannBlowup/Torus/Global/BilinearHalfLine.lean).

**Effect**

*different route*.
Every pointwise bound holds without a continuity assumption on the gain
or the density.

<a id="scope"></a>

## D · Not formalised

<a id="d-threshold"></a>

### D-Threshold · A threshold computable from the proof (Theorem 1, `theo:main`)

**Paper**

The threshold ε₀ > 0 is computable from the proof.

**Lean**

None. `TorusTheorem` in [Statement](BoltzmannBlowup/Torus/Statement.lean) asserts only that some ε₀ > 0
exists. `torusTheorem` in [Main](BoltzmannBlowup/Torus/Main.lean) takes the minimum of the
thresholds of the separate results, and several of these are obtained from
existence statements or chosen with `Classical.choose`, so no explicit
value or formula for ε₀ is given.

**Effect**

*not formalised*.
Every clause holds for all 0 < ε ≤ ε₀ with the ε₀ of the proof, but the
formal statement does not exhibit ε₀ or certify that it can be computed.

<a id="d-remarks"></a>

### D-Remarks · Remarks 2 and 3 and the converse global assertion (after `theo:main`; §4.4)

**Paper**

Remark 2 states that sup_x f_in is not integrable in v, that
‖f(t)‖_{L²_v H^s_x} is infinite for s > 15/4 and 0 ≤ t ≤ 2, and that
V^{3+η} f_in is unbounded. It discusses hard potentials and rapidly
decreasing data. Remark 3 cites a companion note on regularity up to
C^{11,1/2} ∩ H^{13} before focusing. The last paragraph of §4.4 proves
the global converse for s > 15/4.

**Lean**

None.

**Effect**

*not formalised*.
These statements lie outside Theorem 1.

<a id="d-literature"></a>

### D-Literature · Previous results (§1.3)

**Paper**

§1.3 compares the result with earlier work and states that
V^r f ∈ C([0,2], L²_v H^s_x) for s + 3r/2 ≤ 15/4.

**Lean**

None. The compression of Nikol'skii is formalised in the whole-space
library.

**Effect**

*not formalised*.
Context outside Theorem 1.

<a id="additional"></a>

## E · Additional results in Lean

<a id="e-lines"></a>

### E-Lines · The integrated equation on every line (Theorem 1, `theo:main`)

**Paper**

The equation holds in integrated form along every characteristic for all
times. The class of mild solutions asks for almost all characteristics.

**Lean**

The clause `lines` of `Solution` ([B-Solution](#b-solution)) gives
`MildLine d T f z` for every T ≥ 0 and every z. `slabSol_mildLine` in
[Construction/Slab](BoltzmannBlowup/Torus/Construction/Slab.lean) proves it on [0,2], and `MildLine.glue` and
`global_continuation` in [Global/Continuation](BoltzmannBlowup/Torus/Global/Continuation.lean) extend it to all times.
`torusTheorem` derives the almost-everywhere form in the clause `mild`
from it.

**Effect**

*stronger*.
On every line `MildLine` includes the conditions of the mild class:
the velocity integrals exist at almost every time and the gain and the
loss are separately integrable in time, beyond the integrated identity.

<a id="e-sandwich"></a>

### E-Sandwich · The weighted bounds through the focus (§2.4, `eq:sandwich`, (2.8))

**Paper**

e^{−Cε} f^fr ≤ f ≤ f^fr + Cε²P.

**Lean**

`focusing_through_one` in [Construction/Core](BoltzmannBlowup/Torus/Construction/Core.lean) gives, for the same solution on
[0,2], 0 ≤ f ≤ 2dW together with both sides of (2.8), and the integrated
equation on every line with the gain and the loss separately integrable.

**Effect**

*stronger*.
These bounds hold at every point, including t = 1.
