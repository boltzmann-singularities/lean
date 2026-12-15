module

public import BoltzmannBlowup.Fluid.GaussianPulse.Joint.Ratio
public import BoltzmannBlowup.Fluid.GaussianPulse.Comparison

/-!
# Moving transverse coordinate

For the commuting estimate of §5 (`eq:control`), subtract from the
moving position the original axial coordinate times the new direction.
Projection is unchanged. The remaining position is the transformed
transverse vector plus a translation error controlled by the Gaussian.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Joint

open Pulse Lift
open BoltzmannBlowup.Fluid.Classical (Motion)

namespace Across

/-- Direction, reciprocal bracket, normalised transverse vector and
the coefficient of translation in the corrected position. -/
abbrev Coeff := Direction × ℝ × Vel × ℝ

/-- Model parameters for the transverse denominator. -/
def coeff (n : ℕ) (p : Phase) : Coeff :=
  let v := transverse p.2 p.1
  let c := unitScale ‖v‖
  (data n p,c,c • v,c * (drift n p * GaussianPulse.axial p.2 p.1))

/-- Normalised transverse position after subtracting a parallel component. -/
def position (p : Coeff × Param) :=
  act p.1.1.2.1 p.2 p.1.2.2.1 - p.1.2.2.2 • p.2.2

/-- The multiplier that clears the moving denominator of the projection. -/
def multiplier (p : Coeff × Param) := (‖direction p.1.1 p.2‖^2)^2

/-- Normalised transverse denominator as a smooth compact model. -/
def denominator (p : Coeff × Param) :=
  p.1.2.1 ^ 2 * multiplier p + ‖wedge (direction p.1.1 p.2) (position p)‖^2

private theorem smooth_direction : ContDiff ℝ ∞
    (fun p : Coeff × Param => direction p.1.1 p.2) :=
  direction_smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)

private theorem smooth_position : ContDiff ℝ ∞ position :=
  (act_smooth contDiff_fst.fst.snd.fst contDiff_snd contDiff_fst.snd.snd.fst).sub
    (contDiff_fst.snd.snd.snd.smul contDiff_snd.snd)

/-- The multiplier is a polynomial in the moving direction. -/
theorem smooth_multiplier : ContDiff ℝ ∞ multiplier := (smooth_direction.norm_sq ℝ).pow _

/-- The full normalised denominator is jointly smooth in its parameters. -/
theorem smooth_denominator : ContDiff ℝ ∞ denominator :=
  ((contDiff_fst.snd.fst.pow 2).mul smooth_multiplier).add
    ((wedge_smooth.comp (smooth_direction.prodMk smooth_position)).norm_sq ℝ)

variable {n : ℕ} {p : Phase}

/-- Uniform compactness of the transverse model parameters. -/
theorem coeff_le (h : speed n/2 ≤ ‖p.2‖) : ‖coeff n p‖ ≤ 4 := by
  let v := transverse p.2 p.1
  let c := unitScale ‖v‖
  have hc : 0 < c := unitScale_pos _
  have hl : c ≤ 1 := unitScale_le _
  have hv : c * ‖v‖ ≤ 1 := by
    simpa only [abs_norm] using unitScale_mul ‖v‖
  have hd := drift_nonneg n p
  change ‖(data n p,c,c • v,c * (drift n p * GaussianPulse.axial p.2 p.1))‖ ≤ _
  simp only [Prod.norm_def, Real.norm_of_nonneg hc.le, norm_smul_of_nonneg hc.le,
    norm_mul, Real.norm_of_nonneg hd]
  refine max_le (data_le h) (max_le (hl.trans (by norm_num))
    (max_le (hv.trans (by norm_num)) ?_))
  rw [Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (by positivity) hl).trans ?_
  exact (mul_le_mul_of_nonneg_left (abs_axial _ _) hd).trans ((drift_mul h).trans (by norm_num))

private theorem base (p : Phase) :
    transverse p.2 p.1 = p.1 - GaussianPulse.axial p.2 p.1 • Jets.unit p := by
  rw [transverse, GaussianPulse.axial, Jets.unit, smul_smul, div_eq_mul_inv,
    div_eq_mul_inv, mul_assoc, ← mul_inv, sq]

/-- Exact corrected position. The same original axial coefficient is
subtracted along the new direction at every parameter value. -/
theorem position_eq (n : ℕ) (p : Phase) (ε : ℝ) (a : Motion) (q : Phase) :
    position (coeff n p, parameter ε (cost n p) a q) =
      unitScale ‖transverse p.2 p.1‖ •
        ((move ε n p a q).1 - GaussianPulse.axial p.2 p.1 •
          direction (data n p) (parameter ε (cost n p) a q)) := by
  simp only [position,coeff,direction,data,act_parameter _ _ (one_le_cost n p),move,
    map_smul]
  rw [congrArg (a.A q) (base p), map_sub, map_smul]
  module

/-- The polynomial model is the exact ratio of the transverse denominators. -/
theorem denominator_eq (h : speed n/2 ≤ ‖p.2‖) (ε : ℝ) (a : Motion) (q : Phase) :
    denominator (coeff n p, parameter ε (cost n p) a q) =
      multiplier (coeff n p, parameter ε (cost n p) a q) *
      (1 + ‖transverse (move ε n p a q).2 (move ε n p a q).1‖^2) /
      (1 + ‖transverse p.2 p.1‖^2) := by
  let v := direction (data n p) (parameter ε (cost n p) a q)
  have he : transverse v (move ε n p a q).1 =
      transverse (move ε n p a q).2 (move ε n p a q).1 := by
    unfold v
    rw [direction_eq, transverse_smul (inv_pos.mpr (Jets.velocity_ne h))]
  rw [denominator, position_eq]
  change _ * _ + ‖wedge v _‖^2 = _
  rw [wedge_smul, wedge_sub_smul, norm_smul_of_nonneg (unitScale_pos _).le, norm_wedge, he]
  exact normalized ‖transverse p.2 p.1‖ (‖v‖^2) _

/-- The moving transverse factor keeps its initial algebraic weight. -/
theorem bound (ε : ℝ) (m : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ {a : Motion}, a.Tame m M → ∀ n (p : Phase), speed n/2 ≤ ‖p.2‖ →
      Jets.Bound m (Jets.radialWeight ∘ move ε n p a)
        (C * loss m n p * Jets.radialWeight p) := by
  obtain ⟨C,hC,hc⟩ := weight_bound smooth_denominator smooth_multiplier ε m hM
  refine ⟨C,hC,fun {a} ha n p h => ?_⟩
  have h₀ : multiplier (coeff n p,0) = 1 := by
    change (‖direction (data n p) 0‖^2)^2 = 1
    rw [← parameter_zero ε (cost n p) a, direction_unit h, one_pow, one_pow]
  have hh := hc ha n p (coeff n p) (coeff_le h)
    (fun q => ‖transverse (move ε n p a q).2 (move ε n p a q).1‖) h₀ (fun q => by
      rw [move_zero]
      exact denominator_eq h ε a q)
  rw [move_zero] at hh
  exact hh

end Across
end BoltzmannBlowup.Fluid.GaussianPulse.Joint
