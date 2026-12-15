module

public import BoltzmannBlowup.Fluid.GaussianPulse.Scale
public import BoltzmannBlowup.Fluid.Gain.Weights

/-!
# Mass of the anisotropic Gaussian packet profiles

In the derivative bound following (3.6), `eq:data`, the two inverse
brackets have a common integrable majorant in coordinates compressed
only along the velocity. Its Jacobian accounts for the exact single
power of the axial scale B in the two weighted phase integrals.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift Gain

variable {ε T t d η δ B A C : ℝ} {n N : ℕ} {S : Packets} {x y v z : Vel}

namespace Data

/-- Compress the line through z by B. The map is the identity in
the transverse plane, and at the zero direction. -/
def compress (B : ℝ) (z : Vel) : Vel →ₗ[ℝ] Vel :=
  1 + (LinearMap.toSpanSingleton ℝ Vel z).comp
    (((B⁻¹-1)/‖z‖^2) • (innerₗ Vel z))

/-- Rank-one expression for the compression. -/
theorem compress_apply (B : ℝ) (z y : Vel) :
    compress B z y = y + (((B⁻¹-1)/‖z‖^2)*⟪y,z⟫) • z := by
  rw [real_inner_comm z y]
  rfl

private theorem det_one_add (A : ℝ →ₗ[ℝ] Vel) (D : Vel →ₗ[ℝ] ℝ) :
    LinearMap.det (1 + A.comp D) = 1 + D (A 1) := by
  let e := Module.finBasis ℝ Vel
  let b := Module.Basis.singleton Unit ℝ
  have he : LinearMap.det (1 + A.comp D) = LinearMap.det (1 + D.comp A) := by
    rw [← LinearMap.det_toMatrix e,← LinearMap.det_toMatrix b,map_add,map_add,
      LinearMap.toMatrix_one,LinearMap.toMatrix_one,LinearMap.toMatrix_comp e b e,
      LinearMap.toMatrix_comp b e b,Matrix.det_one_add_mul_comm]
  rw [he,LinearMap.det_ring]
  rfl

/-- Exact Jacobian in every nonzero direction. -/
theorem det_compress (B : ℝ) (hz : z ≠ 0) :
    LinearMap.det (compress B z) = B⁻¹ := by
  rw [compress,det_one_add,LinearMap.toSpanSingleton_apply,one_smul,LinearMap.smul_apply]
  change 1 + (B⁻¹-1)/‖z‖^2 * ⟪z,z⟫ = _
  rw [real_inner_self_eq_norm_sq,div_mul_cancel₀]
  · ring
  · exact pow_ne_zero _ (norm_ne_zero_iff.mpr hz)

/-- Pythagoras for the two packet coordinates in the axial profile. -/
theorem norm_split (z y : Vel) :
    ‖y‖^2 = ‖transverse z y‖^2 + (GaussianPulse.axial z y)^2 := by
  by_cases hz : z = 0
  · simp [hz,transverse,GaussianPulse.axial]
  have hn := norm_ne_zero_iff.mpr hz
  have ha := area_sq z y
  rw [mul_pow] at ha
  unfold GaussianPulse.axial
  field_simp
  linarith only [ha]

/-- The compressed norm combines the transverse and the scaled axial coordinates. -/
theorem compress_sq (B : ℝ) (z y : Vel) :
    ‖compress B z y‖^2 = ‖transverse z y‖^2 + (GaussianPulse.axial z y / B)^2 := by
  by_cases hz : z = 0
  · simp [hz,compress_apply,transverse,GaussianPulse.axial]
  have hn := norm_ne_zero_iff.mpr hz
  rw [compress_apply,norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    real_inner_smul_right,norm_split z y]
  unfold GaussianPulse.axial
  simp only [div_eq_mul_inv]
  field_simp
  ring

/-- Discarding either factor of the product does not introduce a
constant in the compressed radial bound. -/
theorem profile_le (n : ℕ) (y z : Vel) :
    profile12 n y z ≤ bracket (compress (axialScale n) z y) ^ (-(12:ℝ)) := by
  rw [Real.rpow_neg (bracket_pos _).le,Real.rpow_ofNat,bracket,
    show 12 = 2*6 by decide,pow_mul,Real.sq_sqrt (by positivity),compress_sq,
    profile12,← mul_inv,← mul_pow]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
  linarith only [mul_nonneg (sq_nonneg ‖transverse z y‖)
    (sq_nonneg (GaussianPulse.axial z y / axialScale n))]

/-- Since the axial length is at least one, isotropic compression
by this length is more than sufficient for a pointwise estimate. -/
theorem isotropic_le (n : ℕ) (y z : Vel) :
    ‖(axialScale n)⁻¹ • y‖ ≤ ‖compress (axialScale n) z y‖ := by
  have hB := axialScale_pos n
  rw [norm_smul_of_nonneg (by positivity),← sq_le_sq₀ (by positivity) (norm_nonneg _),
    mul_pow,compress_sq,norm_split z y,mul_add,div_pow,inv_pow,div_eq_inv_mul]
  exact add_le_add_left (mul_le_of_le_one_left (sq_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_axialScale n)))) _

private theorem linear_mass {f : Vel → ℝ} {L : Vel →ₗ[ℝ] Vel}
    (hi : IntegralBound volume f C) (hm : Measurable f) (hL : LinearMap.det L ≠ 0) :
    IntegralBound volume (fun y => f (L y)) (|(LinearMap.det L)⁻¹| * C) := by
  refine ⟨mul_nonneg (abs_nonneg _) hi.nonneg,?_⟩
  have h : Measurable (fun y => ENNReal.ofReal |f y|) := by fun_prop
  rw [← lintegral_map h L.continuous_of_finiteDimensional.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL,lintegral_smul_measure,
    smul_eq_mul,ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_right hi.le _

end Data

/-- The anisotropic packet occupies one axial length, uniformly in the
velocity direction. In particular, integration costs B and no extra
transverse factors. -/
theorem profile12_mass :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ z, IntegralBound volume (fun y => profile12 n y z)
      (axialScale n * C) := by
  obtain ⟨C,hC,hc⟩ := polynomial_mass (show (3:ℝ)<12 by norm_num)
  refine ⟨C,hC,fun n z => ?_⟩
  have hB := axialScale_pos n
  have hL : IntegralBound volume
      (fun y => bracket (Data.compress (axialScale n) z y) ^ (-(12:ℝ))) (axialScale n*C) := by
    by_cases hz : z = 0
    · simpa only [hz,Data.compress_apply,smul_zero,add_zero] using
        hc.enlarge (le_mul_of_one_le_left hC.le (one_le_axialScale n))
    have hd := Data.det_compress (axialScale n) hz
    have hu := Data.linear_mass hc (by unfold bracket;fun_prop)
      (by rw [hd]; exact (inv_pos.mpr hB).ne' : LinearMap.det (Data.compress (axialScale n) z) ≠ 0)
    rwa [hd, inv_inv,abs_of_pos hB] at hu
  refine hL.mono fun y => ?_
  rw [abs_of_nonneg (show 0 ≤ profile12 n y z by unfold profile12;positivity)]
  exact Data.profile_le n y z

end BoltzmannBlowup.Fluid.GaussianPulse
