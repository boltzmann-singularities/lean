module

public import BoltzmannBlowup.Fluid.Space

/-!
# Free pulses supplied to the perturbation and singularity arguments

The estimates in §3 (`eq:data`, `eq:free`) are uniform in a truncation.
`Output` also records the free density estimates used in §6
(`eq:diff`, `sec:conclude`). We use compact cutoffs giving locally
bounded velocity support before the focusing time. The simultaneous
rotation and dilation estimates are included in a bound for arbitrary
infinitesimal changes of linear coordinates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace BoltzmannBlowup.Fluid.Pulse

/-- Initial phase gradient transported in the spatial direction `i`. -/
def dx (H : Gas) (i : Fin 3) (t : ℝ) (x v : Vel) : ℝ :=
  fderiv ℝ (fun y => H t y v) x (axis i)

/-- Parameters for the simultaneous linear transformation and velocity translation. -/
abbrev Param := (Vel →L[ℝ] Vel) × Vel

/-- A change of phase coordinates preserving the form of the free flight. -/
def transform (ε T : ℝ) (H : Gas) (x v : Vel) (p : Param) : ℝ :=
  H 0 (x + p.1 x - (T / ε) • p.2) (v + p.1 v + p.2)

/-- Common estimates for the infinite and finite pulses in `eq:data`. -/
structure Bounds (ε T δ : ℝ) (bounded : Bool) (H : Gas) : Prop where
  /-- Exact free transport from the initial slice. -/
  free : ∀ t x v, H t x v = H 0 (freeX ε (-t) x v) v
  /-- Smoothness of the free solution in phase space. -/
  smooth : ∀ t, ContDiff ℝ ∞ (Function.uncurry (H t))
  /-- The positive correction dominates the signed component. -/
  nonneg : ∀ t x v, 0 ≤ H t x v
  /-- Smallness in the transported weight. -/
  value : ∀ t x v, H t x v ≤ δ * narrow ε T decayP t x v
  /-- In the bounded case the velocity power can be increased above three. -/
  improved : bounded = true → ∀ t x v, H t x v ≤ δ * narrow ε T (3+1/512) t x v
  /-- Smallness of spatial derivatives in the transported derivative weight. -/
  gradient : ∀ i t x v, |dx H i t x v| ≤ δ * narrow ε T decayQ t x v
  /-- Weighted integrability of the phase density. -/
  moment : ∀ t, Integrable (phaseWeight 2 (H t)) (volume.prod volume) ∧ phaseNorm 2 (H t) ≤ δ
  /-- Weighted integrability of its spatial derivatives. -/
  gradient_moment : ∀ i t, Integrable (phaseWeight (7/4) (dx H i t)) (volume.prod volume) ∧
    phaseNorm (7/4) (dx H i t) ≤ δ

/-- Uniform high-order bounds for an arbitrary family of truncated pulses. -/
structure DerivativeBounds (ε T : ℝ) (H : ℕ → Gas) : Prop where
  /-- Ordinary phase derivatives grow at most polynomially in position. -/
  ordinary : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j x v,
    ‖iteratedFDeriv ℝ m (Function.uncurry (H j 0)) (x,v)‖ ≤
      C * bracket x ^ m * narrow ε T decayP 0 x v
  /-- Derivatives under the commuting transformations have no loss of powers. -/
  joint : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j x v,
    ‖iteratedFDeriv ℝ m (transform ε T (H j) x v) 0‖ ≤ C * narrow ε T decayP 0 x v

/-- Centred second difference with the sign convention of `eq:diff`. -/
def diff (h : ℝ) (f : Vel → ℝ) : ℝ := 2 * f 0 - f (h • axis 0) - f (-(h • axis 0))

/-- A sequence of spacetime windows on which the free density difference
dominates both the attenuation error and any bounded second derivative.
The windows cover every sufficiently small dyadic step at the time
scale in `eq:diff`, with a strict margin in the density power. -/
def DensityGap (T : ℝ) (H : Gas) : Prop :=
  ∃ h τ D : ℕ → ℝ, (∀ n, 0 < h n ∧ 0 < τ n ∧ 0 < D n) ∧
    Tendsto h atTop (𝓝 0) ∧ Tendsto τ atTop (𝓝 0) ∧
    Tendsto (fun n => h n ^ 2 / (τ n * D n)) atTop (𝓝 0) ∧
    Tendsto (fun n => h n * (τ n)^(-(1:ℝ)/16) / D n) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, h n = ((2:ℝ)^n)⁻¹ ∧ τ n = h n ^ ((371:ℝ)/192)) ∧
    Tendsto (fun n => (h n)^((1:ℝ)/128) / D n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ t : ℝ, T-t ∈ Icc (τ n/2) (τ n) → D n ≤ diff (h n) (rho H t)

/-- Spatial derivative of the rescaled density in the bounded branch. -/
def rescaledDensityDerivative (T : ℝ) (H : Gas) (i : Fin 3) (t : ℝ) (x : Vel) : ℝ :=
  fderiv ℝ (fun y => rho H t (ell T t • y)) x (axis i)

/-- The free pulse supplied by §3 for each accuracy δ and each choice
of the final density behaviour. -/
structure Output (ε T : ℝ) (u : Field) (bounded : Bool) (δ : ℝ) (H : Gas) : Prop
    extends Bounds ε T δ bounded H where
  /-- Finite truncations with compactly supported smooth initial data. -/
  truncations : ∃ J : ℕ → Gas,
    (∀ j, Bounds ε T δ bounded (J j)) ∧
    (∀ j, HasCompactSupport (Function.uncurry (J j 0))) ∧
    (∀ j t x v, J j t x v ≤ J (j+1) t x v ∧ J j t x v ≤ H t x v) ∧
    (∀ η > (0:ℝ), ∀ᶠ j in atTop, ∀ t x v, H t x v - J j t x v ≤ η * narrow ε T decayP t x v) ∧
    DerivativeBounds ε T J
  /-- The same estimates for the untruncated data. -/
  derivatives : DerivativeBounds ε T (fun _ => H)
  /-- Uniform boundedness of phase derivatives up to order three. -/
  bounded_three : ∀ m : ℕ, m ≤ 3 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ z, ‖iteratedFDeriv ℝ m (Function.uncurry (H 0)) z‖ ≤ C
  /-- Bounded velocity support locally in space before focusing. -/
  velocity_support : ∀ t < T, ∀ R : ℝ, ∃ L : ℝ, ∀ x v : Vel,
    ‖x‖ ≤ R → L ≤ ‖v‖ → H t x v = 0
  /-- Smoothness of the integrated spatial density. -/
  rho_smooth : ∀ t < T, ContDiff ℝ ∞ (rho H t)
  /-- Finiteness and smoothness in the current space. -/
  current_mem : ∀ t < T, MemX (current ε H t)
  /-- Free current matching, equation `eq:free`. -/
  matching : Tendsto (fun t => xNorm (rescale (ell T t) (current ε H t - u t))) (𝓝[<] T) (𝓝 0)
  /-- Concentration of the density at the origin. -/
  concentration : bounded = false → Tendsto (fun t => rho H t 0) (𝓝[<] T) atTop
  /-- Local smallness of the density derivatives after rescaling. -/
  density_gradient : bounded = true → ∀ i, ∀ R : ℝ,
    (∀ t < T, MemLp (rescaledDensityDerivative T H i t) 3
      (volume.restrict (Metric.ball 0 R))) ∧
    Tendsto (fun t => (eLpNorm (rescaledDensityDerivative T H i t) 3
      (volume.restrict (Metric.ball 0 R))).toReal) (𝓝[<] T) (𝓝 0)
  /-- Detection of a singularity at zero velocity in the bounded branch. -/
  gap : bounded = true → DensityGap T H

end BoltzmannBlowup.Fluid.Pulse
