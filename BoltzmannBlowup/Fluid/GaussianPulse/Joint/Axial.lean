module

public import BoltzmannBlowup.Fluid.GaussianPulse.Joint.Ratio
public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Axial

/-!
# The moving axial coordinate under a similarity

Section 5 (`eq:control`) only differentiates along joint rotations,
dilations and translations of velocity at fixed free position.
The similarity identity converts the large initial scalar product
into a multiple of the original axial coordinate, keeping even
high-order derivatives under control.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Joint

open Pulse Lift
open BoltzmannBlowup.Fluid.Classical (Motion)

namespace Along

/-- The normalised direction, inverse axial bracket, bounded initial
axial coordinate and the coefficient of the translation error. -/
abbrev Coeff := Direction × ℝ × ℝ × Vel

/-- Bounded data of the axial denominator model. -/
def coeff (n : ℕ) (p : Phase) : Coeff :=
  let t := Jets.axialCoord n p
  let c := unitScale t
  (data n p,c,c * t,(c * drift n p / axialScale n) • p.1)

/-- Squared length of the moving direction. -/
def multiplier (p : Coeff × Param) :=
  ‖direction p.1.1 p.2‖^2

/-- The moving axial ratio before normalising by the new direction. -/
def coordinate (p : Coeff × Param) :=
  ‖act p.1.1.2.1 p.2 p.1.1.1‖^2 * p.1.2.2.1 +
    ⟪act p.1.1.2.1 p.2 p.1.2.2.2,p.2.2⟫

/-- The normalised denominator of the axial factor. -/
def denominator (p : Coeff × Param) :=
  p.1.2.1^2 * multiplier p + coordinate p ^ 2

/-- Smooth dependence of the multiplier on all parameters. -/
theorem smooth_multiplier : ContDiff ℝ ∞ multiplier :=
  (direction_smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)).norm_sq ℝ

/-- Smoothness of the model of the scalar product. -/
theorem smooth_coordinate : ContDiff ℝ ∞ coordinate :=
  (((act_smooth contDiff_fst.fst.snd.fst contDiff_snd contDiff_fst.fst.fst).norm_sq ℝ).mul
    contDiff_fst.snd.snd.fst).add
    ((act_smooth contDiff_fst.fst.snd.fst contDiff_snd
      contDiff_fst.snd.snd.snd).inner ℝ contDiff_snd.snd)

/-- Smoothness of the complete axial denominator. -/
theorem smooth_denominator : ContDiff ℝ ∞ denominator :=
  ((contDiff_fst.snd.fst.pow 2).mul smooth_multiplier).add (smooth_coordinate.pow 2)

variable {n : ℕ} {p : Phase}

/-- Compactness of the normalised axial coefficients. -/
theorem coeff_le (h : speed n/2 ≤ ‖p.2‖) : ‖coeff n p‖ ≤ 4 := by
  let t := Jets.axialCoord n p
  let c := unitScale t
  have hc : 0 < c := unitScale_pos _
  have hl : c ≤ 1 := unitScale_le _
  have hd := drift_nonneg n p
  have hs := axialScale_pos n
  change ‖(data n p,c,c * t,(c * drift n p / axialScale n) • p.1)‖ ≤ _
  simp only [Prod.norm_def, norm_mul, Real.norm_eq_abs, abs_of_pos hc,
    norm_smul_of_nonneg (show 0 ≤ c * drift n p / axialScale n by positivity)]
  refine max_le (data_le h) (max_le (hl.trans (by norm_num))
    (max_le ((unitScale_mul t).trans (by norm_num)) ?_))
  rw [div_mul_eq_mul_div, mul_assoc]
  exact (div_le_self (by positivity) (one_le_axialScale n)).trans
    ((mul_le_of_le_one_left (by positivity) hl).trans ((drift_mul h).trans (by norm_num)))

private theorem product_eq (h : speed n/2 ≤ ‖p.2‖) (ε : ℝ) (a : Motion) (q : Phase) :
    ‖direction (data n p) (parameter ε (cost n p) a q)‖ * Jets.axialCoord n (move ε n p a q) =
      ⟪a.A q p.1, direction (data n p) (parameter ε (cost n p) a q)⟫ / axialScale n := by
  have hv := inv_pos.mpr (Jets.velocity_ne h)
  rw [Jets.axialCoord, Jets.inner_axial, direction_eq, ← mul_div_assoc, mul_comm]
  congr 2
  change GaussianPulse.axial _ _ = GaussianPulse.axial _ (move ε n p a q).1
  rw [GaussianPulse.axial, GaussianPulse.axial, real_inner_smul_right, norm_smul_of_nonneg hv.le,
    mul_div_mul_left _ _ hv.ne']

/-- The similarity property preserves the axial component, up to the
scale factor and the explicit translation error. -/
theorem coordinate_eq (h : speed n/2 ≤ ‖p.2‖) (ε : ℝ) (a : Motion) (q : Phase) :
    coordinate (coeff n p, parameter ε (cost n p) a q) =
      unitScale (Jets.axialCoord n p) *
        (‖direction (data n p) (parameter ε (cost n p) a q)‖ *
          Jets.axialCoord n (move ε n p a q)) := by
  rw [product_eq h]
  simp only [coordinate,coeff,direction,data,act_parameter _ _ (one_le_cost n p),
    map_smul, real_inner_smul_left, inner_add_right, real_inner_smul_right]
  rw [inner_eq a q _ _ (Jets.unit_norm h), Jets.inner_unit]
  unfold Jets.axialCoord
  ring

/-- The axial model is the exact ratio of the squared brackets after
clearing the velocity length. -/
theorem denominator_eq (h : speed n/2 ≤ ‖p.2‖) (ε : ℝ) (a : Motion) (q : Phase) :
    denominator (coeff n p, parameter ε (cost n p) a q) =
      multiplier (coeff n p, parameter ε (cost n p) a q) *
        (1 + (Jets.axialCoord n (move ε n p a q))^2) / (1 + (Jets.axialCoord n p)^2) := by
  rw [denominator, coordinate_eq h]
  exact normalized (Jets.axialCoord n p)
    ‖direction (data n p) (parameter ε (cost n p) a q)‖ _

/-- All derivatives in the moving frame retain the initial axial weight. -/
theorem bound (ε : ℝ) (m : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ {a : Motion}, a.Tame m M → ∀ n (p : Phase), speed n/2 ≤ ‖p.2‖ →
      Jets.Bound m (Jets.axialWeight n ∘ move ε n p a)
        (C * loss m n p * Jets.axialWeight n p) := by
  obtain ⟨C,hC,hc⟩ := weight_bound smooth_denominator smooth_multiplier ε m hM
  refine ⟨C,hC,fun {a} ha n p h => ?_⟩
  have h₀ : multiplier (coeff n p,0) = 1 := by
    change ‖direction (data n p) 0‖^2 = 1
    rw [← parameter_zero ε (cost n p) a, direction_unit h, one_pow]
  have hh := hc ha n p (coeff n p) (coeff_le h)
    (fun q => Jets.axialCoord n (move ε n p a q)) h₀ (fun q => by
      rw [move_zero]
      exact denominator_eq h ε a q)
  rw [move_zero] at hh
  exact hh

end Along
end BoltzmannBlowup.Fluid.GaussianPulse.Joint
