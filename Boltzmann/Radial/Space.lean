module

public import Boltzmann.Radial.Tail
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Radial estimates in velocity space

The estimates in §2, `eq:radial` (2.4), before passing to the radial variable.
`radial_reduction` gives the Jacobian with the exact factor `4π` on any
measurable positive set of radii. The annular and tail estimates
`radialWeight_comparison_space` and `radialKernel_comparison_space`
are then applied to the three-dimensional integration variable `z`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Filter Set Real MeasureTheory
open scoped Topology

/-- Radial integration for a measurable set of positive radii in three dimensions,
with the Jacobian absorbed into `g`. This uses Euclidean volume on both spaces. -/
theorem radial_reduction {s : Set ℝ} (hs : MeasurableSet s) (h0 : s ⊆ Ioi 0)
    {f g : ℝ → ℝ} (hj : ∀ R : ℝ, 0 < R → R ^ 2 * f R = g R) :
    (IntegrableOn (fun z : Vel => f ‖z‖) ((fun z : Vel => ‖z‖) ⁻¹' s) ↔ IntegrableOn g s) ∧
    (∫ z : Vel in (fun z : Vel => ‖z‖) ⁻¹' s, f ‖z‖) = 4 * π * (∫ R in s, g R) := by
  have hd : Module.finrank ℝ Vel = 3 := by simp [Vel]
  have hv : volume.real (Metric.ball (0 : Vel) 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
    ring
  have hms : MeasurableSet ((fun z : Vel => ‖z‖) ⁻¹' s) := hs.preimage measurable_norm
  have he : ((fun z : Vel => ‖z‖) ⁻¹' s).indicator (fun z => f ‖z‖) =
      fun z : Vel => s.indicator f ‖z‖ := by
    funext z
    by_cases hz : ‖z‖ ∈ s <;> simp [hz]
  have he' : EqOn (fun R : ℝ => R ^ 2 * s.indicator f R) (s.indicator g) (Ioi 0) := by
    intro R hR
    by_cases hs' : R ∈ s
    · simp only [indicator_of_mem hs', hj R hR]
    · simp [hs']
  rw [← integrable_indicator_iff hms, ← integral_indicator hms, he,
    integrable_fun_norm_addHaar (volume : Measure Vel) (f := s.indicator f),
    integral_fun_norm_addHaar (volume : Measure Vel) (s.indicator f), hd, hv]
  simp only [show 3 - 1 = (2 : ℕ) by rfl, smul_eq_mul, nsmul_eq_mul]
  rw [integrableOn_congr_fun he' measurableSet_Ioi,
    integrableOn_indicator_iff hs.nullMeasurableSet, inter_eq_self_of_subset_left h0,
    setIntegral_congr_fun measurableSet_Ioi he', setIntegral_indicator hs,
    inter_eq_self_of_subset_right h0]
  exact ⟨Iff.rfl, by push_cast; ring⟩

private theorem radialWeight_jacobian (a : ℝ) (n : ℕ) (R : ℝ) (hR : 0 < R) :
    R ^ 2 * radialWeight (a - 2) n R = radialWeight a n R := by
  unfold radialWeight
  rw [← mul_assoc, ← rpow_natCast, ← rpow_add hR]
  push_cast
  ring_nf

/-- The spatial radial weight has a finite integral on each annulus away from zero. -/
theorem integrableOn_radialWeight_Ioc_space (a : ℝ) (n : ℕ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (T : ℝ) : IntegrableOn (fun z : Vel => radialWeight (a - 2) n ‖z‖)
      ((fun z : Vel => ‖z‖) ⁻¹' Ioc R₀ T) := by
  have hs : Ioc R₀ T ⊆ Ioi 0 := fun _ hx => hR₀.trans hx.1
  exact (radial_reduction measurableSet_Ioc hs (radialWeight_jacobian a n)).1.mpr
    (integrableOn_radialWeight_Ioc a n hR₀ T)

/-- The radial weight with one or more derivatives on the slow factor is integrable
in velocity on the entire tail. -/
theorem integrableOn_slow_error_space {a p R₀ : ℝ} (ha : a < 1) (hp : 1 ≤ p)
    (hR₀ : 1 ≤ R₀) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    IntegrableOn (fun z : Vel => ‖z‖ ^ (a - 3 - min (i : ℝ) p) * log ‖z‖ ^ n)
      ((fun z : Vel => ‖z‖) ⁻¹' Ioi R₀) := by
  have hs := Ioi_subset_Ioi (zero_le_one.trans hR₀)
  refine (radial_reduction measurableSet_Ioi hs
    (f := fun R => R ^ (a - 3 - min (i : ℝ) p) * log R ^ n)
    (g := fun R => R ^ (a - 1 - min (i : ℝ) p) * log R ^ n) ?_).1.mpr
    (integrableOn_slow_error ha hp hR₀ hi n)
  intro R hR
  rw [← mul_assoc, ← rpow_natCast, ← rpow_add hR]
  push_cast
  ring_nf

private theorem radialKernel_jacobian (a : ℝ) (n : ℕ) (b u R : ℝ) (hR : 0 < R) :
    R ^ 2 * radialKernel (a - 2) n b u R = radialKernel a n b u R := by
  unfold radialKernel
  rw [← mul_assoc, radialWeight_jacobian a n R hR]

/-- The weighted radial tail is integrable in the original velocity variable. -/
theorem integrableOn_radialKernel_Ioi_space {a b R₀ u : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hR₀ : 1 ≤ R₀) (hu : 0 < u) (n : ℕ) :
    IntegrableOn (fun z : Vel => radialKernel (a - 2) n b u ‖z‖)
      ((fun z : Vel => ‖z‖) ⁻¹' Ioi R₀) := by
  have hs := Ioi_subset_Ioi (zero_le_one.trans hR₀)
  exact (radial_reduction measurableSet_Ioi hs (radialKernel_jacobian a n b u)).1.mpr
    (integrableOn_radialKernel_Ioi ha hab hR₀ hu n)

/-- The unweighted integral over the velocity annulus has the full rate. -/
theorem radialWeight_comparison_space {a R₀ : ℝ} (ha : 0 ≤ a) (hR₀ : 1 ≤ R₀) (n : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
      c * rate a n u ≤
        (∫ z : Vel in (fun z : Vel => ‖z‖) ⁻¹' Ioc R₀ (1 / u), radialWeight (a - 2) n ‖z‖) ∧
      (∫ z : Vel in (fun z : Vel => ‖z‖) ⁻¹' Ioc R₀ (1 / u), radialWeight (a - 2) n ‖z‖) ≤
        C * rate a n u := by
  obtain ⟨c, C, hc, hC, h⟩ := radialWeight_comparison ha hR₀ n
  refine ⟨4 * π * c, 4 * π * C, by positivity, by positivity, ?_⟩
  filter_upwards [h] with u hu
  have hs : Ioc R₀ (1 / u) ⊆ Ioi 0 := fun _ hx => (zero_lt_one.trans_le hR₀).trans hx.1
  rw [(radial_reduction measurableSet_Ioc hs (radialWeight_jacobian a n)).2,
    mul_assoc (4 * π) c, mul_assoc (4 * π) C]
  exact ⟨mul_le_mul_of_nonneg_left hu.1 (by positivity),
    mul_le_mul_of_nonneg_left hu.2 (by positivity)⟩

/-- The weighted velocity integral in `eq:radial` has the full rate. -/
theorem radialKernel_comparison_space {a b R₀ : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 1 < b)
    (hR₀ : 1 ≤ R₀) (n : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
      c * rate a n u ≤
        (∫ z : Vel in (fun z : Vel => ‖z‖) ⁻¹' Ioi R₀, radialKernel (a - 2) n b u ‖z‖) ∧
      (∫ z : Vel in (fun z : Vel => ‖z‖) ⁻¹' Ioi R₀, radialKernel (a - 2) n b u ‖z‖) ≤
        C * rate a n u := by
  obtain ⟨c, C, hc, hC, h⟩ := radialKernel_comparison ha ha1 hb hR₀ n
  refine ⟨4 * π * c, 4 * π * C, by positivity, by positivity, ?_⟩
  filter_upwards [h] with u hu
  have hs := Ioi_subset_Ioi (zero_le_one.trans hR₀)
  rw [(radial_reduction measurableSet_Ioi hs (radialKernel_jacobian a n b u)).2,
    mul_assoc (4 * π) c, mul_assoc (4 * π) C]
  exact ⟨mul_le_mul_of_nonneg_left hu.1 (by positivity),
    mul_le_mul_of_nonneg_left hu.2 (by positivity)⟩

end Boltzmann
