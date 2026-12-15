module

public import BoltzmannBlowup.Fluid.GaussianPulse.Joint.Data

/-!
# Gaussian and velocity cutoff along the moving frame

In the commuting estimate for `eq:control`, write $Y=ry$. Dividing
the transformed Gaussian by its value at the base point gives a
smooth model in the bounded coefficients $Y/(1+|Y|)$ and
$(1+|Y|)^{-2}$. The normalised packet velocity similarly stays
bounded on the annular cutoff.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Joint

open Pulse Lift
open BoltzmannBlowup.Fluid.Classical (Motion)

/-- Polynomial inhomogeneous position cost to the derivative order. -/
def loss (m n : ℕ) (p : Phase) : ℝ := cost n p ^ m

/-- Every power of the cost is at least one. -/
theorem one_le_loss (m n : ℕ) (p : Phase) : 1 ≤ loss m n p := one_le_pow₀ (one_le_cost n p)

/-- Gaussian ratio in bounded variables. -/
def gaussianModel (p : (Vel × ℝ) × Param) : ℝ :=
  Real.exp (-(2 * ⟪p.1.1,p.2.1 p.1.1⟫ + p.1.2 * ‖p.2.1 p.1.1‖^2))

/-- The ratio model is smooth on the whole parameter space. -/
theorem gaussianModel_smooth : ContDiff ℝ ∞ gaussianModel := by
  have hy : ContDiff ℝ ∞ (fun p : (Vel × ℝ) × Param => p.1.1) := contDiff_fst.fst
  have hm : ContDiff ℝ ∞ (fun p : (Vel × ℝ) × Param => p.2.1 p.1.1) :=
    contDiff_snd.fst.clm_apply hy
  exact ((contDiff_const.mul (hy.inner ℝ hm)).add
    (contDiff_fst.snd.mul (hm.norm_sq ℝ))).neg.exp

private def gaussianData (n : ℕ) (p : Phase) :=
  (Jets.width n p • radius n • p.1, (cost n p)⁻¹)

private theorem gaussianData_le (n : ℕ) (p : Phase) : ‖gaussianData n p‖ ≤ 4 := by
  have hc := one_le_cost n p
  rw [gaussianData,Prod.norm_def,norm_smul_of_nonneg (Jets.width_pos n p).le,
    Real.norm_of_nonneg (by positivity)]
  refine max_le (le_trans ?_ (by norm_num : (1:ℝ) ≤ 4))
    ((inv_le_one_of_one_le₀ hc).trans (by norm_num))
  rw [Jets.width, inv_mul_le_iff₀ (by positivity), mul_one]
  exact le_add_of_nonneg_left zero_le_one

private theorem gaussian_model_eq (n : ℕ) (p : Phase) (u : Param) :
    Real.exp (-‖act (cost n p)⁻¹ u (radius n • p.1)‖^2) =
      gaussian n p.1 * gaussianModel (gaussianData n p,u) := by
  have hw := Jets.width_pos n p
  simp only [gaussian, gaussianModel, gaussianData, act, map_smul, norm_add_sq_real,
    cost_inv, real_inner_smul_right, real_inner_smul_left,
    norm_smul_of_nonneg hw.le, norm_smul_of_nonneg (sq_nonneg (Jets.width n p))]
  rw [← Real.exp_add]
  congr 1
  ring

variable {M : ℝ}

/-- Derivatives of the Gaussian retain its full value at the base point,
up to powers of the inhomogeneous position. -/
theorem gaussian_bound (ε : ℝ) (m : ℕ) (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ {a : Motion}, a.Tame m M → ∀ n p,
      Jets.Bound m (fun q => gaussian n (move ε n p a q).1)
        (C * loss m n p * gaussian n p.1) := by
  obtain ⟨C,hC,hc⟩ := model_bound gaussianModel_smooth ε m hM
  refine ⟨C,hC,fun {a} ha n p => hc ha (one_le_cost n p) _
    (gaussianData_le n p) (Real.exp_pos _).le ?_⟩
  filter_upwards with q
  rw [← gaussian_model_eq, act_parameter _ _ (one_le_cost n p), map_smul]
  rfl

/-- Smooth model of the velocity cutoff in the moving frame. -/
def cutoffModel (p : (Direction × ℝ) × Param) : ℝ :=
  ζ (p.1.2 * ‖direction p.1.1 p.2‖)

/-- The cutoff only uses a squared norm, so the model is globally smooth. -/
theorem cutoffModel_smooth : ContDiff ℝ ∞ cutoffModel := by
  have hd : ContDiff ℝ ∞ (fun p : (Direction × ℝ) × Param => direction p.1.1 p.2) :=
    direction_smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hs : ContDiff ℝ ∞ (fun p : (Direction × ℝ) × Param =>
      (p.1.2 * ‖direction p.1.1 p.2‖)^2) := by
    simp only [mul_pow]
    exact (contDiff_fst.snd.pow _).mul (hd.norm_sq ℝ)
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul hs).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub hs))

/-- Uniform estimates on all derivatives of the cutoff within the velocity shell. -/
theorem cutoff_bound (ε : ℝ) (m : ℕ) (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ {a : Motion}, a.Tame m M → ∀ n (p : Phase),
      speed n / 2 ≤ ‖p.2‖ → ‖p.2‖ ≤ 4 * speed n →
      Jets.Bound m (fun q => ζ (‖(move ε n p a q).2‖ / speed n)) (C * loss m n p) := by
  obtain ⟨C,hC,hc⟩ := model_bound cutoffModel_smooth ε m hM
  refine ⟨C,hC,fun {a} ha n p hl hu => ?_⟩
  have hs := speed_pos n
  have hn := Jets.velocity_ne hl
  rw [← mul_one (C * _)]
  refine hc ha (one_le_cost n p) (data n p,‖p.2‖ / speed n)
    (by rw [Prod.norm_def,Real.norm_of_nonneg (by positivity)]
        exact max_le (data_le hl) ((div_le_iff₀ hs).mpr hu)) zero_le_one ?_
  filter_upwards with q
  rw [one_mul, cutoffModel, direction_eq, norm_smul_of_nonneg (by positivity)]
  congr 1
  field_simp

end BoltzmannBlowup.Fluid.GaussianPulse.Joint
