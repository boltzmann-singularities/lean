module

public import BoltzmannBlowup.Characteristics.Cylinder
public import BoltzmannBlowup.Collision.Product
public import BoltzmannBlowup.Conservation.Polar
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Angular integrability for the supremum moment

Section 2.9, `rem:schwartz` and `eq:moment`. For unit directions ω, σ,
the chord length ‖ω + σ‖ is twice the cosine of the half-angle.
`lintegral_inv_chord` controls its reciprocal, retaining the infinite
value at antipodal directions. We estimate the area of a cap by
enclosing its cone in a cylinder and integrate the distribution function.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

namespace BoltzmannBlowup

private theorem cap_in_cylinder (e ω : sphere (0 : Vel) 1) {B r : ℝ}
    (hb : 0 < B) (hω : ‖ω.val + e.val‖ ≤ B) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ‖inner ℝ e.val (r • ω.val)‖ < 1 ∧
    ‖r • ω.val - inner ℝ e.val (r • ω.val) • e.val‖ < B := by
  have he : ‖e.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using e.property
  have hu : ‖ω.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using ω.property
  have hc : ‖ω.val - inner ℝ e.val ω.val • e.val‖ ^ 2 ≤ ‖ω.val + e.val‖ ^ 2 := by
    rw [transverse_sq _ _ he, norm_add_sq_real, he, real_inner_comm e.val ω.val]
    linarith only [sq_nonneg (inner ℝ e.val ω.val + 1)]
  have hle := ((Real.le_sqrt_of_sq_le hc).trans (Real.sqrt_sq (norm_nonneg _)).le).trans hω
  constructor
  · refine (norm_inner_le_norm _ _).trans_lt ?_
    rw [he, one_mul, norm_smul, Real.norm_of_nonneg hr.1.le, hu, mul_one]
    exact hr.2
  · rw [real_inner_smul_right, ← smul_smul, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hr.1.le]
    exact (mul_le_mul_of_nonneg_left hle hr.1.le).trans_lt (mul_lt_of_lt_one_left hb hr.2)

/-- The area of a spherical cap of chord radius B is at most 6πB². -/
theorem sphere_cap_area_le (e : sphere (0 : Vel) 1) {B : ℝ} (hb : 0 < B) :
    (volume : Measure Vel).toSphere {ω | ‖ω.val + e.val‖ ≤ B} ≤
      ENNReal.ofReal (6 * Real.pi * B ^ 2) := by
  have hm : MeasurableSet {ω : sphere (0 : Vel) 1 | ‖ω.val + e.val‖ ≤ B} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [Measure.toSphere_apply' _ hm, show Module.finrank ℝ Vel = 3 by simp [Vel]]
  have hc : Ioo (0 : ℝ) 1 • (Subtype.val '' {ω : sphere (0 : Vel) 1 | ‖ω.val + e.val‖ ≤ B}) ⊆
      {x : Vel | ‖inner ℝ e.val x‖ < 1 ∧ ‖x - inner ℝ e.val x • e.val‖ < B} := by
    intro x hx
    obtain ⟨r,hr,_,⟨ω,hω,rfl⟩,rfl⟩ := Set.mem_smul.mp hx
    exact cap_in_cylinder e ω hb hω hr
  refine (mul_le_mul_right (measure_mono hc) _).trans_eq ?_
  rw [cylinder_volume e zero_lt_one hb, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

private theorem lintegral_inv_square_one :
    (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-2 : ℝ))) = 1 := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] (fun t => t ^ (-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
  norm_num

/-- The reciprocal half-angle factor in §2.9 is integrable uniformly in the
fixed direction. Here the denominator is twice the cosine of the half-angle. -/
theorem lintegral_inv_chord (e : sphere (0 : Vel) 1) :
    (∫⁻ ω, (ENNReal.ofReal ‖ω.val + e.val‖)⁻¹ ∂(volume : Measure Vel).toSphere) ≤
      3 * (volume : Measure Vel).toSphere univ := by
  let A := fun t : ℝ => (volume : Measure Vel).toSphere
    {ω | ENNReal.ofReal t ≤ (ENNReal.ofReal ‖ω.val + e.val‖)⁻¹}
  have hsmall : (∫⁻ t in Ioc (0 : ℝ) 1, A t) ≤ ENNReal.ofReal (4 * Real.pi) := by
    refine (lintegral_mono (g := fun _ => (volume : Measure Vel).toSphere univ)
      fun _ => measure_mono (subset_univ _)).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one, sphere_area]
  have hlarge : (∫⁻ t in Ioi (1 : ℝ), A t) ≤ ENNReal.ofReal (6 * Real.pi) := by
    refine (setLIntegral_mono' (g := fun t : ℝ => ENNReal.ofReal (6 * Real.pi) *
      ENNReal.ofReal (t ^ (-2 : ℝ))) measurableSet_Ioi ?_).trans_eq ?_
    · intro t ht
      have hp : 0 < t := zero_lt_one.trans ht
      have hsub : {ω : sphere (0 : Vel) 1 |
          ENNReal.ofReal t ≤ (ENNReal.ofReal ‖ω.val + e.val‖)⁻¹} ⊆
          {ω | ‖ω.val + e.val‖ ≤ t⁻¹} := by
        intro ω hω
        have hi := ENNReal.inv_le_inv.mpr hω
        rw [inv_inv, ← ENNReal.ofReal_inv_of_pos hp,
          ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr hp.le)] at hi
        exact hi
      refine ((measure_mono hsub).trans (sphere_cap_area_le e (inv_pos.mpr hp))).trans_eq ?_
      rw [Real.rpow_neg hp.le, Real.rpow_ofNat, inv_pow, ENNReal.ofReal_mul (by positivity)]
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_square_one, mul_one]
  rw [lintegral_eq_lintegral_measure_ofReal_le _ (by fun_prop),
    ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  refine (add_le_add hsmall hlarge).trans ?_
  rw [sphere_area, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [Real.pi_pos])

end BoltzmannBlowup
