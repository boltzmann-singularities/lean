module

public import Boltzmann.Angular.Weak.Remainder
public import Boltzmann.Angular.Convergence
public import Boltzmann.Construction.Difference

/-!
# Integrable angular increments in the symmetric weak formulation

Section 5. After cancellation in the azimuthal mean, the angular
integral has a uniform bound quadratic in relative speed. The same
estimate applies to every hard angular truncation.

Section 5 (`sec:limit`). See `Symmetric.Bounds.angular_bound` and
`Symmetric.Bounds.tendsto_angularJump`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Symmetric
open MeasureTheory Set Topology Filter Povzner

variable {φ : Test} {M s : ℝ} {N : Bool} {μ : Measure ℝ}

/-- Restrict the spacetime test to a given time and position. -/
def slice (φ : Test) (t : ℝ) (x : Vel) : Vel → ℝ := fun z => φ (t, x, z)

/-- Continuity of each velocity observable. -/
theorem Bounds.continuous (h : Bounds φ M) (t : ℝ) (x : Vel) : Continuous (slice φ t x) :=
  h.smooth.continuous.comp (f := fun z => (t, x, z)) (by fun_prop)

/-- Joint measurability of the averaged increment for a measurable family
of velocity observables. -/
theorem measurable_mean {α : Type*} [MeasurableSpace α] {ψ : α → Vel → ℝ}
    (hψ : Measurable (Function.uncurry ψ)) {v w : α → Vel} {ρ : α → ℝ}
    (hv : Measurable v) (hw : Measurable w) (hρ : Measurable ρ) :
    Measurable (fun z => meanJump (ψ z) (v z) (w z) (ρ z)) := by
  have hv' : Measurable (fun p : α × Vel => v p.1) := hv.comp measurable_fst
  have hw' : Measurable (fun p : α × Vel => w p.1) := hw.comp measurable_fst
  have hρ' : Measurable (fun p : α × Vel => ρ p.1) := hρ.comp measurable_fst
  let σ := fun p : α × Vel =>
    scatter (NormedSpace.normalize (v p.1 - w p.1)) (ρ p.1) p.2
  have hs : Measurable σ := by unfold σ scatter NormedSpace.normalize; fun_prop
  have hu : Measurable (fun p : α × Vel => ‖v p.1 - w p.1‖ • σ p) :=
    (hv'.sub hw').norm.smul hs
  have htest (u : α × Vel → Vel) (h : Measurable u) : Measurable (fun p => ψ p.1 (u p)) :=
    hψ.comp (measurable_fst.prodMk h)
  have hj : Measurable (Function.uncurry (fun z ω => jump (ψ z) (v z) (w z) (ρ z) ω)) :=
    ((htest _ ((measurable_const (a := (1/2 : ℝ))).smul ((hv'.add hw').add hu))).add
      (htest _ ((measurable_const (a := (1/2 : ℝ))).smul ((hv'.add hw').sub hu)))).sub
        ((htest _ hv').add (htest _ hw'))
  exact (stronglyMeasurable_integral_azimuth (hv.sub hw) hj.stronglyMeasurable).measurable

/-- Measurability of the full angular integral, including the varying axis. -/
theorem measurable_angularJump (μ : Measure ℝ) [SFinite μ] {α : Type*} [MeasurableSpace α]
    {ψ : α → Vel → ℝ} (hψ : Measurable (Function.uncurry ψ)) {v w : α → Vel}
    (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun z => angularJump μ (ψ z) (v z) (w z)) := by
  have h : Measurable (Function.uncurry (fun z : α × ℝ => ψ z.1)) :=
    hψ.comp (measurable_fst.fst.prodMk measurable_snd)
  exact ((measurable_mean h (hv.comp measurable_fst) (hw.comp measurable_fst)
    measurable_snd).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- The test coefficient in the quadratic velocity majorant. -/
def angleConstant (A : AngularLaw s N) (M : ℝ) : ℝ := 10 * M * ∫ ρ, ρ ^ 2 ∂A.μ

/-- Nonnegative coefficient. -/
theorem angleConstant_nonneg (A : AngularLaw s N) (hM : 0 ≤ M) :
    0 ≤ angleConstant A M :=
  mul_nonneg (by positivity) (integral_nonneg fun ρ => sq_nonneg ρ)

/-- Absolute convergence of the angular average after azimuthal cancellation. -/
theorem Bounds.integrable_mean (h : Bounds φ M) (A : AngularLaw s N)
    (t : ℝ) (x v w : Vel) :
    Integrable (meanJump (slice φ t x) v w) A.μ := by
  apply (A.integrable_sq.const_mul (10 * M * (1 + ‖v - w‖ ^ 2))).mono'
    (measurable_meanJump (h.continuous t x) v w).aestronglyMeasurable
  filter_upwards [A.ae_mem] with ρ hρ
  rw [Real.norm_eq_abs]
  exact h.meanJump_bound t x v w hρ

/-- Every submeasure obeys the same bound as the full angular law. -/
theorem Bounds.angular_bound (h : Bounds φ M) (A : AngularLaw s N) (hμ : μ ≤ A.μ)
    (t : ℝ) (x v w : Vel) :
    |angularJump μ (slice φ t x) v w| ≤ angleConstant A M * (1 + ‖v - w‖ ^ 2) := by
  let c := 10 * M * (1 + ‖v - w‖ ^ 2)
  have hi := h.integrable_mean A t x v w
  change |∫ ρ, meanJump (slice φ t x) v w ρ ∂μ| ≤ _
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_measure hμ (Eventually.of_forall fun _ => norm_nonneg _) hi.norm).trans
  refine (integral_mono_ae hi.norm (A.integrable_sq.const_mul c) ?_).trans_eq ?_
  · filter_upwards [A.ae_mem] with ρ hρ
    rw [Real.norm_eq_abs]
    exact h.meanJump_bound t x v w hρ
  · rw [integral_const_mul]
    unfold c angleConstant
    ring

/-- Convergence with the azimuthal integral taken first. -/
theorem Bounds.tendsto_angularJump (h : Bounds φ M) (A : AngularLaw s N)
    (t : ℝ) (x v w : Vel) :
    Tendsto (fun b => angularJump (A.μ.restrict (Icc b 1)) (slice φ t x) v w)
      (𝓝[>] 0) (𝓝 (angularJump A.μ (slice φ t x) v w)) :=
  A.tendsto_integral_restrict (h.integrable_mean A t x v w)

end Boltzmann.Symmetric
