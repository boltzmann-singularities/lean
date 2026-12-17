module

public import Boltzmann.Angular.Weak.Angle
public import Boltzmann.Angular.Weak.Flight
public import Boltzmann.Uniqueness.Profiles

/-!
# Absolute pair bounds and convergence of the angular restriction

Section 5, symmetric weak formulation. We use a common majorant on
the whole slab, retaining both spatial envelopes and gaining a power
of the relative speed upon integration over time and position.

Section 5 (`sec:limit`). See `Symmetric.Bounds.integrable_increment` and
`Symmetric.Bounds.tendsto_increment`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Symmetric
open MeasureTheory Set Geometry Filter Topology Povzner Uniqueness

/-- The incoming pair rate, before multiplication by the test increment. -/
def rate (γ : ℝ) (g : Vel → ℝ) (y : Vel × Vel) : ℝ :=
  ‖y.1 - y.2‖ ^ γ * g y.1 * g y.2

/-- The integrand in the symmetric weak formulation for one velocity slice. -/
def increment (γ : ℝ) (μ : Measure ℝ) (g ψ : Vel → ℝ) (y : Vel × Vel) : ℝ :=
  rate γ g y * angularJump μ ψ y.1 y.2

/-- The complete spacetime integrand, with the azimuthal mean innermost. -/
def density (γ : ℝ) (μ : Measure ℝ) (f : Gas) (φ : Test) (z : PairSpace) : ℝ :=
  increment γ μ (f z.1.1 z.1.2) (slice φ z.1.1 z.1.2) z.2

variable {φ : Test} {M p γ s t K : ℝ} {N : Bool} {μ : Measure ℝ}
  {g : Vel → ℝ} {x : Vel} {A : AngularLaw s N}

/-- The weighted incoming rate is controlled by the geometric majorant. -/
theorem rate_bound (hg : Profile p t x K g) (γ : ℝ) (y : Vel × Vel) :
    |rate γ g y| * (1 + ‖y.1 - y.2‖ ^ 2) ≤ K ^ 2 * pairCost p γ t x y.1 y.2 := by
  have hK := hg.nonneg
  have hw := W_pos p t x y.1
  unfold rate
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    _ ≤ ‖y.1 - y.2‖ ^ γ * (K * W p t x y.1) * (K * W p t x y.2) *
        (1 + ‖y.1 - y.2‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left (hg.bound _) (by positivity)) (hg.bound _) (abs_nonneg _)
          (by positivity)) (by positivity)
    _ = _ := by unfold pairCost; ring

/-- The bare incoming density is integrable on almost every slice. -/
theorem integrable_rate (hg : Profile p t x K g)
    (hi : Integrable (fun y : Vel × Vel => pairCost p γ t x y.1 y.2) (volume.prod volume)) :
    Integrable (rate γ g) (volume.prod volume) := by
  have hm := hg.continuous.measurable
  refine (hi.const_mul (K ^ 2)).mono' (by unfold rate; fun_prop) ?_
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]
    exact (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right
      (sq_nonneg _))).trans (rate_bound hg γ y)

/-- Uniform estimate on the symmetrised density under all angular restrictions. -/
theorem Bounds.increment_bound (h : Bounds φ M) (hg : Profile p t x K g)
    (hμ : μ ≤ A.μ) (γ : ℝ) (y : Vel × Vel) :
    ‖increment γ μ g (slice φ t x) y‖ ≤
      angleConstant A M * K ^ 2 * pairCost p γ t x y.1 y.2 := by
  rw [Real.norm_eq_abs, increment, abs_mul]
  refine (mul_le_mul_of_nonneg_left (h.angular_bound A hμ t x y.1 y.2)
    (abs_nonneg (rate γ g y))).trans ?_
  rw [mul_left_comm, mul_assoc (angleConstant A M) (K ^ 2)]
  exact mul_le_mul_of_nonneg_left (rate_bound hg γ y) (angleConstant_nonneg _ h.nonneg)

/-- Measurability of the velocity-pair density on one slice. -/
theorem measurable_increment (γ : ℝ) (μ : Measure ℝ) [SFinite μ] {ψ : Vel → ℝ}
    (hg : Measurable g) (hψ : Measurable ψ) : Measurable (increment γ μ g ψ) := by
  have h : Measurable (Function.uncurry (fun _y : Vel × Vel => ψ)) := hψ.comp measurable_snd
  exact (show Measurable (rate γ g) by unfold rate; fun_prop).mul
    (measurable_angularJump μ h measurable_fst measurable_snd)

/-- Integrability of the pair increment for every angular restriction. -/
theorem Bounds.integrable_increment (h : Bounds φ M) (hg : Profile p t x K g)
    [SFinite μ] (hμ : μ ≤ A.μ)
    (hi : Integrable (fun y : Vel × Vel => pairCost p γ t x y.1 y.2) (volume.prod volume)) :
    Integrable (increment γ μ g (slice φ t x)) (volume.prod volume) :=
  (hi.const_mul (angleConstant A M * K ^ 2)).mono'
    (measurable_increment γ μ hg.continuous.measurable
      (h.continuous t x).measurable).aestronglyMeasurable
    (Eventually.of_forall (h.increment_bound hg hμ γ))

/-- Convergence of the angular restriction in the pair integral. -/
theorem Bounds.tendsto_increment (h : Bounds φ M) (A : AngularLaw s N)
    (hg : Profile p t x K g)
    (hi : Integrable (fun y : Vel × Vel => pairCost p γ t x y.1 y.2) (volume.prod volume)) :
    Tendsto (fun b => ∫ y, increment γ (A.μ.restrict (Icc b 1)) g
        (slice φ t x) y ∂(volume.prod volume))
      (𝓝[>] 0) (𝓝 (∫ y, increment γ A.μ g (slice φ t x) y ∂(volume.prod volume))) := by
  have : SFinite A.μ := by unfold AngularLaw.μ AngularLaw.thetaMeasure; infer_instance
  let bound := fun y : Vel × Vel => angleConstant A M * K ^ 2 * pairCost p γ t x y.1 y.2
  refine tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun _ => (measurable_increment _ _ hg.continuous.measurable
      (h.continuous t x).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun y =>
      h.increment_bound hg Measure.restrict_le_self γ y)
    (hi.const_mul _) (Eventually.of_forall fun y => ?_)
  exact tendsto_const_nhds.mul (h.tendsto_angularJump A t x y.1 y.2)

end Boltzmann.Symmetric
