module

public import BoltzmannBlowup.Fluid.GaussianPulse.Basic
public import BoltzmannBlowup.Fluid.JointLift.Plane
public import BoltzmannBlowup.Fluid.Pulse.Decay

/-!
# Volume of an anisotropic packet

For §3.3, `eq:free`, we retain four powers of each of the weights
in `eq:liftdecay`. In orthonormal coordinates along the velocity the
longitudinal integral has length scale K. The transverse integral has
a fixed value. This gives the factor K in the squared error estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Signed

open Pulse Lift

open JointLift.Plane

/-- The weight remaining after paying for the Gaussian cutoff derivative. -/
def weight (K : ℝ) (z y : Vel) : ℝ :=
  bracket (transverse z y)^(-(4:ℝ)) * bracket (K⁻¹ • y)^(-(4:ℝ))

/-- Nonnegativity of the product weight. -/
theorem weight_nonneg (K : ℝ) (z y : Vel) : 0 ≤ weight K z y :=
  mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (Real.rpow_nonneg (bracket_pos _).le _)

/-- The weight does not increase the uniform norm. -/
theorem weight_le_one (K : ℝ) (z y : Vel) : weight K z y ≤ 1 := by
  have h (x : Vel) : bracket x^(-(4:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by norm_num)
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (bracket_pos _).le _) (h _)).trans (h _)

/-- Integrable comparison function in dimensions one and two. -/
def radialTail {E : Type} [NormedAddCommGroup E] (y : E) :=
  Real.sqrt (1 + ‖y‖^2)^(-(4:ℝ))

private theorem tail_nonneg {E : Type} [NormedAddCommGroup E] (y : E) :
    0 ≤ radialTail y := Real.rpow_nonneg (Real.sqrt_nonneg _) _

private theorem tail_anti {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : E} {y : F} (h : ‖x‖ ≤ ‖y‖) : radialTail y ≤ radialTail x := by
  refine Real.rpow_le_rpow_of_nonpos (by positivity) (Real.sqrt_le_sqrt ?_) (by norm_num)
  gcongr

private theorem tail_line : Integrable (radialTail (E := ℝ)) := by
  convert! (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 4)
    (by norm_num)) using 1
  funext x
  exact (Real.rpow_div_two_eq_sqrt _ (by positivity : 0 ≤ 1 + ‖x‖^2)).symm

private theorem tail_plane : Integrable (radialTail (E := Disc)) := by
  convert! (integrable_rpow_neg_one_add_norm_sq (E := Disc) (μ := volume) (r := 4)
    (by norm_num [Disc])) using 1
  funext x
  exact (Real.rpow_div_two_eq_sqrt _ (by positivity : 0 ≤ 1 + ‖x‖^2)).symm

/-- Absolute constant from the longitudinal and transverse integrals. -/
def weightMass : ℝ := (∫ a : ℝ, radialTail a) * ∫ u : Disc, radialTail u

/-- The product of the two masses is nonnegative. -/
theorem weightMass_nonneg : 0 ≤ weightMass :=
  mul_nonneg (integral_nonneg tail_nonneg) (integral_nonneg tail_nonneg)

private theorem direction (z : Vel) :
    ∃ e : Vel, ‖e‖ = 1 ∧ ∀ y, ‖project e y‖ ≤ ‖transverse z y‖ := by
  by_cases hz : z = 0
  · refine ⟨axis 0,axis_norm _,fun y => ?_⟩
    simp only [hz,transverse,smul_zero,sub_zero]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [JointLift.Plane.radius (axis_norm 0) y]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨JointLift.Plane.normal z,normal_unit hz,fun y => le_of_eq ?_⟩
  rw [project_apply,JointLift.Plane.normal,real_inner_smul_left,smul_smul,
    transverse,real_inner_comm z,div_eq_mul_inv,← inv_pow]
  rw [show ‖z‖⁻¹ * ⟪z,y⟫ * ‖z‖⁻¹ = ⟪z,y⟫ * ‖z‖⁻¹ ^ 2 by ring]

private theorem weight_continuous (K : ℝ) (z : Vel) : Continuous (weight K z) := by
  have hc : Continuous (fun y : Vel => bracket y^(-(4:ℝ))) :=
    (show Continuous bracket by unfold bracket; fun_prop).rpow_const
      (fun x => Or.inl (bracket_pos x).ne')
  exact (hc.comp (show Continuous (transverse z) by unfold transverse; fun_prop)).mul
    (hc.comp (show Continuous (fun y : Vel => K⁻¹ • y) by fun_prop))

/-- Four powers of each factor give an L¹ norm of order K,
uniformly over the choice of the velocity direction. -/
theorem weight_integral {K : ℝ} (hK : 0 < K) (z : Vel) :
    Integrable (weight K z) ∧ (∫ y, weight K z y) ≤ weightMass * K := by
  obtain ⟨e,he,hp⟩ := direction z
  obtain ⟨L,hL,h⟩ := frame e he
  let g := fun a : ℝ => radialTail (K⁻¹ * a)
  let F := fun p : ℝ × Disc => g p.1 * radialTail p.2
  have hg : Integrable g := tail_line.comp_smul (inv_ne_zero hK.ne')
  have hi : Integrable F := by
    rw [Measure.volume_eq_prod]
    exact hg.mul_prod tail_plane
  have hF : Integrable (fun y => F (L y)) := hL.integrable_comp_of_integrable hi
  have hm (y : Vel) : weight K z y ≤ F (L y) := by
    have ha : ‖K⁻¹ * (L y).1‖ ≤ ‖K⁻¹ • y‖ := by
      rw [norm_mul, norm_smul,(h y).1,Real.norm_eq_abs (⟪e,y⟫)]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans_eq
        (by rw [he,one_mul])) (norm_nonneg _)
    rw [weight,mul_comm]
    exact mul_le_mul (tail_anti ha) (tail_anti ((h y).2.trans_le (hp y)))
      (tail_nonneg (transverse z y)) (tail_nonneg _)
  have hw : Integrable (weight K z) := hF.mono' (weight_continuous K z).aestronglyMeasurable
    (.of_forall fun y => by rw [Real.norm_of_nonneg (weight_nonneg _ _ _)]; exact hm y)
  refine ⟨hw,(integral_mono hw hF hm).trans_eq ?_⟩
  rw [hL.integral_comp L.measurableEmbedding F, Measure.volume_eq_prod ℝ Disc,
    show F = fun p : ℝ × Disc => g p.1 * radialTail p.2 from rfl,integral_prod_mul g radialTail]
  have hG : (∫ a : ℝ, g a) = K * ∫ a : ℝ, radialTail a := by
    unfold g
    rw [Measure.integral_comp_mul_left radialTail,inv_inv,abs_of_pos hK,smul_eq_mul]
  rw [hG,weightMass]
  ring

end BoltzmannBlowup.Fluid.GaussianPulse.Signed
