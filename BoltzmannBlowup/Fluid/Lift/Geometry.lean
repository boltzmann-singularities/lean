module

public import BoltzmannBlowup.Fluid.Lift.Average
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Anisotropic weights on transport lines

Section §3, `sec:inverse`, `eq:liftdecay`. The factor of inverse speed
comes from integrating `lineWeight` in time. The joint derivative costs
at most the product of the temporal and sheared phase weights, by
`joint_norm`. These arguments replace integration by parts in the
frequency variables.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Lift

/-- Axial coordinate along a (possibly unnormalised) velocity. -/
def longitudinal (z y : Vel) : ℝ := ⟪y, z⟫ / ‖z‖

/-- Distance along the axis after flight. -/
theorem longitudinal_le {z : Vel} (hz : 0 < ‖z‖) (y : Vel) (t : ℝ) :
    ‖longitudinal z y - ‖z‖ * t‖ ≤ ‖y - t • z‖ := by
  have h : longitudinal z y - ‖z‖ * t = ⟪y - t • z, z⟫ / ‖z‖ := by
    rw [longitudinal, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  rw [h, Real.norm_eq_abs, abs_div, abs_of_pos hz, div_le_iff₀ hz]
  exact abs_real_inner_le_norm _ _

/-- Orthogonal projection does not increase the distance to any point on the line. -/
theorem transverse_le {z : Vel} (hz : 0 < ‖z‖) (y : Vel) (t : ℝ) :
    ‖transverse z y‖ ≤ ‖y - t • z‖ := by
  let a := ⟪y,z⟫ / ‖z‖^2
  have ha : ⟪y,z⟫ = a * ‖z‖^2 := (div_mul_cancel₀ _ (pow_ne_zero _ hz.ne')).symm
  change ‖y - a • z‖ ≤ _
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ha]
  nlinarith only [sq_nonneg ((a-t)*‖z‖)]

private theorem bracket_upper (v : Vel) : bracket v ≤ 1 + ‖v‖ := by
  rw [bracket, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [norm_nonneg v]⟩

/-- Transverse weight paid by spatial decay alone. -/
theorem transverse_weight_le {z : Vel} (hz : 0 < ‖z‖) (y : Vel) (K t : ℝ) :
    bracket (transverse z y) ≤ 1 + ‖shear K t (y,z)‖ :=
  (bracket_upper _).trans (add_le_add le_rfl
    ((transverse_le hz y t).trans (norm_fst_le (shear K t (y,z)))))

/-- Full scaled spatial weight paid by temporal and phase decay. -/
theorem scaled_weight_le {K : ℝ} (hK : 1 ≤ K) (y z : Vel) (t : ℝ) :
    bracket (K⁻¹ • y) ≤ (1 + ‖shear K t (y,z)‖) * (1 + ‖t‖) := by
  have hp := zero_lt_one.trans_le hK
  have ha : K⁻¹ • y = K⁻¹ • (y - t • z) + t • (K⁻¹ • z) := by
    rw [smul_sub, smul_comm K⁻¹ t, sub_add_cancel]
  refine (bracket_upper _).trans ?_
  rw [ha]
  refine (add_le_add le_rfl (norm_add_le _ _)).trans ?_
  rw [norm_smul_of_nonneg (by positivity : 0 ≤ K⁻¹), norm_smul t]
  have hf : K⁻¹ * ‖y - t • z‖ ≤ ‖shear K t (y,z)‖ :=
    (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hK)).trans
      (norm_fst_le (shear K t (y,z)))
  have hs : ‖K⁻¹ • z‖ ≤ ‖shear K t (y,z)‖ := norm_snd_le (shear K t (y,z))
  nlinarith only [hf, mul_le_mul_of_nonneg_left hs (norm_nonneg t), norm_nonneg t]

/-- A simultaneous linear perturbation of both variables, with a velocity shift. -/
def joint (y z : Vel) : (Vel →L[ℝ] Vel) × Vel →L[ℝ] Phase where
  toFun p := (p.1 y, p.1 z + p.2)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, add_apply,
    Prod.mk_add_mk]; congr 1; abel
  map_smul' r p := by simp [smul_add]
  cont := by fun_prop

/-- The cost of joint derivatives is uniform after the shear. -/
theorem joint_norm {K : ℝ} (hK : 1 ≤ K) (y z : Vel) (t : ℝ) :
    ‖(shear K t).comp (joint y z)‖ ≤ (1 + ‖shear K t (y,z)‖) * (1 + ‖t‖) := by
  have hp := zero_lt_one.trans_le hK
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  change ‖(p.1 y - t • (p.1 z + p.2), K⁻¹ • (p.1 z + p.2))‖ ≤ _
  rw [Prod.norm_def, smul_add, smul_add, sub_add_eq_sub_sub, ← map_smul,
    ← map_sub, ← map_smul]
  have hl (w : Vel) (hw : ‖w‖ ≤ ‖shear K t (y,z)‖) : ‖p.1 w‖ ≤ ‖shear K t (y,z)‖ * ‖p‖ := by
    refine (p.1.le_opNorm w).trans ?_
    rw [mul_comm]
    exact mul_le_mul hw (norm_fst_le _) (norm_nonneg _) (norm_nonneg _)
  apply max_le
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    refine (add_le_add (hl _ (norm_fst_le (shear K t (y,z))))
      (mul_le_mul_of_nonneg_left (norm_snd_le _) (norm_nonneg t))).trans ?_
    nlinarith only [norm_nonneg p, mul_nonneg
      (mul_nonneg (norm_nonneg (shear K t (y,z))) (norm_nonneg t)) (norm_nonneg p)]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg (by positivity : 0 ≤ K⁻¹)]
    refine (add_le_add (hl _ (norm_snd_le (shear K t (y,z))))
      ((mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hK)).trans
        (norm_snd_le p))).trans ?_
    nlinarith only [mul_nonneg (mul_nonneg
      (show 0 ≤ 1 + ‖shear K t (y,z)‖ by positivity) (norm_nonneg t)) (norm_nonneg p)]

/-- Integrable time weight left over after extracting the two decay factors. -/
def lineWeight (a R t : ℝ) : ℝ := ((1 + ‖a - R*t‖)^2)⁻¹

/-- The fixed numerical integral for the line weight. -/
def lineConst : ℝ := ∫ x : ℝ, ((1 + ‖x‖)^2)⁻¹

/-- Nonnegativity of the normalising integral. -/
theorem lineConst_nonneg : 0 ≤ lineConst :=
  integral_nonneg fun _ => by positivity

/-- Integrability of the translated line weight. -/
theorem lineWeight_integrable (a : ℝ) {R : ℝ} (hR : 0 < R) :
    Integrable (lineWeight a R) := by
  have hi : Integrable (fun x : ℝ => ((1 + ‖x‖)^2)⁻¹) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
    simpa only [Real.rpow_neg (add_nonneg zero_le_one (norm_nonneg _)), Real.rpow_two] using h
  exact (hi.comp_sub_left a).comp_smul hR.ne'

/-- The change of variable on the transport line produces the inverse speed. -/
theorem lineWeight_integral (a : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ t, lineWeight a R t) = R⁻¹ * lineConst := by
  unfold lineWeight
  rw [Measure.integral_comp_mul_left (fun x => ((1 + ‖a - x‖)^2)⁻¹) R,
    integral_sub_left_eq_self (fun x : ℝ => ((1 + ‖x‖)^2)⁻¹) volume a,
    abs_of_pos (inv_pos.mpr hR), smul_eq_mul]
  rfl

end BoltzmannBlowup.Fluid.Lift
