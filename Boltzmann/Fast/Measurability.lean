module

public import Boltzmann.Collision.Operator
public import Boltzmann.Estimates

/-!
# Measurability for velocity integration

The angular integral J of §2 (`eq:slow` (2.2)) depends on the velocity through
its radius and axis. The result `measurable_slow` uses the common ball
law before taking either angular integral. The result
`measurable_integrand` then applies to the operator in `eq:change` (2.1).
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast
open MeasureTheory Set

/-- The possibly divergent angular measure is s-finite. -/
theorem angular_sFinite {s : ℝ} {N : Bool} (L : AngularLaw s N) : SFinite L.μ := by
  unfold AngularLaw.μ AngularLaw.thetaMeasure
  infer_instance

/-- The azimuthal average is jointly measurable in axis and angle. -/
theorem measurable_azimuth_integral {h : Vel → ℝ} (hh : Measurable h) (v : Vel) :
    Measurable (fun p : Vel × ℝ => ∫ ω, h (v + (‖p.1 - v‖ * p.2) • ω) ∂azimuth (p.1 - v)) := by
  have hq : Measurable (fun q : (Vel × ℝ) × Vel => (q.1.1 - v, q.2)) := by fun_prop
  have ht := measurable_tangentDir.comp hq
  simp only [Function.comp_def, Function.uncurry] at ht
  have hr : Measurable (fun q : (Vel × ℝ) × Vel => ‖q.1.1 - v‖ * q.1.2) := by fun_prop
  have hm : Measurable (fun q : (Vel × ℝ) × Vel =>
      h (v + (‖q.1.1 - v‖ * q.1.2) • tangentDir (q.1.1 - v) q.2)) := by
    exact hh.comp (measurable_const.add (hr.smul ht))
  have he (p : Vel × ℝ) :
      (∫ ω, h (v + (‖p.1 - v‖ * p.2) • ω) ∂azimuth (p.1 - v)) =
        ∫ y, h (v + (‖p.1 - v‖ * p.2) • tangentDir (p.1 - v) y) ∂ballLaw := by
    have hi : Measurable (fun ω : Vel => h (v + (‖p.1 - v‖ * p.2) • ω)) :=
      hh.comp (show Continuous (fun ω : Vel => v + (‖p.1 - v‖ * p.2) • ω) by fun_prop).measurable
    exact integral_map (measurable_tangentDir_left _).aemeasurable hi.aestronglyMeasurable
  simp_rw [he]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := ballLaw)).measurable

/-- Measurability in the fast velocity with the axis z − v as in the operator. -/
theorem measurable_slow (γ : ℝ) (μ : Measure ℝ) [SFinite μ] {h : Vel → ℝ}
    (hh : Measurable h) (v : Vel) :
    Measurable (fun z => slow γ μ h v ‖z - v‖ (z - v)) := by
  have hm : Measurable (fun q : Vel × ℝ =>
      Real.sqrt (1 + q.2 ^ 2) ^ (3 + γ) *
      (∫ ω, h (v + (‖q.1 - v‖ * q.2) • ω) ∂azimuth (q.1 - v)) - h v) :=
    ((show Measurable (fun q : Vel × ℝ => Real.sqrt (1 + q.2 ^ 2) ^ (3 + γ)) by fun_prop).mul
      (measurable_azimuth_integral hh v)).sub measurable_const
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- The velocity integrand, keeping the two arguments of the operator separate. -/
def integrand (γ : ℝ) (μ : Measure ℝ) (g h : Vel → ℝ) (v z : Vel) : ℝ :=
  ‖z - v‖ ^ γ * g z * slow γ μ h v ‖z - v‖ (z - v)

/-- The velocity integral is the operator used in the Carleman formula. -/
theorem integral_integrand (γ : ℝ) (μ : Measure ℝ) (g h : Vel → ℝ) (v : Vel) :
    (∫ z, integrand γ μ g h v z) = collision γ μ g h v := rfl

/-- Measurability of the velocity integrand. -/
theorem measurable_integrand (γ : ℝ) (μ : Measure ℝ) [SFinite μ] {g h : Vel → ℝ}
    (hg : Measurable g) (hh : Measurable h) (v : Vel) :
    Measurable (integrand γ μ g h v) :=
  ((show Measurable (fun z : Vel => ‖z - v‖ ^ γ) by fun_prop).mul hg).mul
    (measurable_slow γ μ hh v)

/-- Measurability of time derivatives on interior time slices follows from
phase regularity. -/
theorem measurable_timeD {k i : ℕ} {f : Gas} (hf : PhaseRegular k f) (hi : i ≤ k)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2) (x : Vel) :
    Measurable (timeD i f t x) := by
  have hm := (hf.phase i hi t (Ioo_subset_Icc_self ht)).continuous.measurable
  rw [show timeD i f t x = slabD i f t x by funext z; exact (hf.slabD_eq hi ht x z).symm]
  exact hm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)

end Boltzmann.Fast
