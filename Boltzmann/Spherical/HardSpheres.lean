module

public import Boltzmann.Spherical.Kernel
public import Boltzmann.Applications.HardSpheres

/-!
# Hard spheres in the full scattering sphere formula

For equation (1.1) (`eq:boltz`), the constant one half on the whole
sphere gives folded cross section one. With kinetic exponent one the
kernel is simply half the relative speed. The directions parallel and
antiparallel to the relative velocity have zero area. For coincident
velocities the kinetic factor vanishes.

See `HardSpheres.Q_eq_integral` and `HardSpheres.value_iff`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.HardSpheres

open MeasureTheory Set Spherical
open scoped Real RealInnerProductSpace

/-- Differential cross section before folding the sphere. -/
def crossSection (_ : ℝ) : ℝ := 1 / 2

/-- The full-sphere hard sphere cross section is measurable. -/
theorem measurable_crossSection : Measurable crossSection := measurable_const

/-- Nonnegativity in the original cosine variable. -/
theorem crossSection_nonnegative : Nonnegative crossSection :=
  fun _ _ => by unfold crossSection; norm_num

/-- Folding the two hemispheres recovers the hard sphere density. -/
theorem density_crossSection : Spherical.density crossSection = HardSpheres.density := by
  funext θ
  norm_num [Spherical.density, crossSection, HardSpheres.density]

/-- The original angular law meets Grad's condition after folding. -/
theorem angularCutoff : BoltzmannChallenge.AngularCutoff (Spherical.density crossSection) := by
  rw [density_crossSection, BoltzmannChallenge.AngularCutoff, density_integral]
  exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top⟩

/-- The two polar directions associated with a moving partner are null
in the product measure. At coincident velocities the cosine is zero. -/
theorem ae_cosine_open (v : Vel) :
    ∀ᵐ z ∂events, ⟪NormedSpace.normalize (v - z.1), z.2.val⟫ ∈ Ioo (-1 : ℝ) 1 := by
  have hm : Measurable (fun z : Vel × Direction =>
      ⟪NormedSpace.normalize (v - z.1), z.2.val⟫) := by
    unfold NormedSpace.normalize
    fun_prop
  unfold events
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage hm)).mpr
  filter_upwards with w
  by_cases hv : v = w
  · filter_upwards with σ
    simp [hv, NormedSpace.normalize]
  let e := NormedSpace.normalize (v - w)
  have he : ‖e‖ = 1 := NormedSpace.norm_normalize (sub_ne_zero.mpr hv)
  have h : ∀ᵐ σ ∂(volume : Measure Vel).toSphere.map Subtype.val,
      ⟪e, σ⟫ ∈ Ioo (-1 : ℝ) 1 := by
    rw [map_sphere_azimuth]
    exact Measure.ae_smul_measure ((Area.ae_hemispheres he).mono fun _ hh => hh.1) _
  have hme : Measurable (fun σ : Vel => ⟪e, σ⟫) := (continuous_const.inner continuous_id).measurable
  exact (ae_map_iff measurable_subtype_coe.aemeasurable
    (p := fun σ => ⟪e, σ⟫ ∈ Ioo (-1 : ℝ) 1) (measurableSet_Ioo.preimage hme)).mp h

/-- Almost everywhere the hard sphere kernel is half the relative speed. -/
theorem ae_weight (v : Vel) :
    ∀ᵐ z ∂events, weight 1 crossSection 0 v z.1 z.2.val = ‖v - z.1‖ / 2 := by
  filter_upwards [ae_cosine_open v] with z hz
  have hc : |⟪NormedSpace.normalize (v - z.1), z.2.val⟫| ≤ Real.cos 0 := by
    rw [Real.cos_zero]
    exact (abs_lt.mpr hz).le
  have hmem : ⟪NormedSpace.normalize (v - z.1), z.2.val⟫ ∈
      {c | c ∈ Ioo (-1 : ℝ) 1 ∧ |c| ≤ Real.cos 0} := ⟨hz, hc⟩
  rw [weight, cut, indicator_of_mem hmem, crossSection, Real.rpow_one]
  ring

/-- Absolute convergence of gain and loss with the uncut hard sphere kernel. -/
theorem finite_iff (f : Vel → ℝ) (v : Vel) :
    Spherical.Finite 1 crossSection 0 f v ↔
      Integrable (fun z : Vel × Direction => ‖v - z.1‖ / 2 *
        (|f (postW v z.1 z.2.val) * f (postV v z.1 z.2.val)| + |f z.1 * f v|)) events := by
  apply integrable_congr
  filter_upwards [ae_weight v] with z hz
  simp only [hz, size]

/-- The signed hard sphere integral over velocity times the unit sphere,
with no endpoint indicators. -/
theorem Q_eq_integral (f : Vel → ℝ) (v : Vel) :
    Q 1 crossSection 0 f v =
      ∫ z : Vel × Direction, ‖v - z.1‖ / 2 *
        (f (postW v z.1 z.2.val) * f (postV v z.1 z.2.val) - f z.1 * f v) ∂events := by
  apply integral_congr_ae
  filter_upwards [ae_weight v] with z hz
  simp only [hz, jump]

/-- The cutoff collision predicate is exactly absolute convergence of the
two terms and equality with the signed full-sphere integral. -/
theorem value_iff (f : Vel → ℝ) (v : Vel) (q : ℝ) :
    Value 1 false crossSection f v q ↔
      Integrable (fun z : Vel × Direction => ‖v - z.1‖ / 2 *
        (|f (postW v z.1 z.2.val) * f (postV v z.1 z.2.val)| + |f z.1 * f v|)) events ∧
      (∫ z : Vel × Direction, ‖v - z.1‖ / 2 *
        (f (postW v z.1 z.2.val) * f (postV v z.1 z.2.val) - f z.1 * f v) ∂events) = q := by
  simp only [Value, Bool.false_eq_true, ite_false, finite_iff, Q_eq_integral]

end Boltzmann.HardSpheres
