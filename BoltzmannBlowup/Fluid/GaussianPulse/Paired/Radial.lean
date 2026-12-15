module

public import BoltzmannBlowup.Fluid.Pulse.Decay
public import BoltzmannBlowup.Fluid.Space.Dilation
public import BoltzmannBlowup.Fluid.Space.Sobolev
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The full inverse square root of the axial length

Section 3.3, the positive part of `eq:free`. The minimum in the paired
estimate has to be retained at the critical exponent. Dilation by the
total width gives a majorant proportional to $|x|^{-1}\langle x\rangle^{-1}$.
Its square is integrable at zero and at infinity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Paired

open Pulse

private def radialWeight (x : Vel) : ℝ := (‖x‖ * bracket x)⁻¹

private theorem radialWeight_mem : MemLp radialWeight 2 volume := by
  have hb : Measurable radialWeight := by unfold radialWeight bracket; fun_prop
  rw [← integrable_norm_rpow_iff hb.aestronglyMeasurable (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_ofNat]
  have hm : AEStronglyMeasurable (fun x => ‖radialWeight x‖^2) volume :=
    (hb.norm.pow_const 2).aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0:Vel) 1), integrableOn_union]
  constructor
  · refine integrableOn_ball_of_norm_le_rpow (by simp [Vel])
      (α := 2) (C := 1) (by norm_num [Vel]) ?_ hm
    filter_upwards with x
    have h := bracket_pos x
    rw [Real.norm_of_nonneg (sq_nonneg _), radialWeight, Real.norm_of_nonneg (by positivity),
      Real.rpow_neg (norm_nonneg x), Real.rpow_ofNat, one_mul, inv_pow]
    by_cases hx : x = 0
    · simp [hx]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (norm_nonneg x)
        (le_mul_of_one_le_right (norm_nonneg x) (one_le_bracket x)) 2)
  · refine (((integrable_power (by norm_num : (3:ℝ) < 4)).const_mul 4).restrict).mono'
      hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    have h : 0 < ‖x‖ := by linarith
    have hb' := bracket_pos x
    rw [Real.norm_of_nonneg (sq_nonneg _), radialWeight, Real.norm_of_nonneg (by positivity),
      Real.rpow_neg hb'.le, Real.rpow_ofNat]
    have h' : bracket x ≤ 2 * ‖x‖ := by linarith [bracket_le x]
    field_simp
    nlinarith only [pow_le_pow_left₀ hb'.le h' 2]

/-- The two available pointwise estimates combined, at width $W$. -/
def radialBound (W : ℝ) (x : Vel) : ℝ :=
  min 1 (bracket x / W) * bracket x ^ (-(2:ℝ))

/-- Positivity of the pointwise majorant. -/
theorem radialBound_pos {W : ℝ} (hW : 0 < W) (x : Vel) : 0 < radialBound W x := by
  have := bracket_pos x
  unfold radialBound
  positivity

private theorem radialBound_scaled {W : ℝ} (hW : 0 < W) {x : Vel} (hx : x ≠ 0) :
    radialBound W (W • x) ≤ (2 / W^2) * radialWeight x := by
  let b := bracket (W • x)
  let m := min 1 (b / W)
  have hb : 0 < b := bracket_pos _
  have hg := bracket_pos x
  have hn := norm_pos_iff.mpr hx
  have h : W * ‖x‖ ≤ b := by
    simpa only [norm_smul_of_nonneg hW.le] using norm_le_bracket (W • x)
  have hm : 0 ≤ m := by unfold m; positivity
  have h' : W * m * bracket x ≤ 2 * b := by
    have ht : m * W ≤ b := (le_div_iff₀ hW).mp (min_le_right _ _)
    have hu : m * (W * ‖x‖) ≤ b :=
      (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans h
    linarith only [ht, hu, mul_le_mul_of_nonneg_left (bracket_le x) (mul_nonneg hW.le hm)]
  change m * b ^ (-(2:ℝ)) ≤ _ * (‖x‖ * bracket x)⁻¹
  rw [Real.rpow_neg hb.le, Real.rpow_ofNat]
  field_simp
  nlinarith only [mul_le_mul h' h (by positivity) (by positivity)]

private theorem radialBound_L2 {f : Vel → Vel} {A W : ℝ} (hA : 0 ≤ A) (hW : 0 < W)
    (hf : Continuous f) (h : ∀ x, ‖f x‖ ≤ A * radialBound W x) :
    MemLp f 2 volume ∧ (eLpNorm f 2 volume).toReal ≤
      (2 * (eLpNorm radialWeight 2 volume).toReal) * A * W ^ (-(1:ℝ)/2) := by
  have hm : MemLp f 2 volume := by
    refine (lp_comparison hA hf (memLp_power (by norm_num : (3:ℝ) < 2 * (2:ℝ≥0∞).toReal))
      (fun x => (h x).trans (mul_le_mul_of_nonneg_left ?_ hA))).1
    exact mul_le_of_le_one_left (Real.rpow_nonneg (bracket_pos x).le _) (min_le_left _ _)
  refine ⟨hm, ?_⟩
  have hb : ∀ᵐ x : Vel ∂volume, ‖f (W • x)‖ ≤ ((A * (2 / W^2)) • radialWeight) x := by
    filter_upwards [show ∀ᵐ x : Vel ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
    refine (h _).trans ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (radialBound_scaled hW hx) hA
  have he := ENNReal.toReal_mono (radialWeight_mem.const_smul (A * (2 / W^2))).eLpNorm_ne_top
    (eLpNorm_mono_ae_real (memLp_dilate hm hW).aestronglyMeasurable hb)
  rw [real_eLpNorm_dilate hm hW, ENNReal.toReal_ofNat, eLpNorm_const_smul, ENNReal.toReal_mul,
    toReal_eNorm, Real.norm_of_nonneg (by positivity)] at he
  refine le_of_mul_le_mul_left (he.trans_eq ?_) (by positivity)
  rw [← mul_assoc (W ^ _), mul_right_comm (W ^ _), ← Real.rpow_add hW, show -(3:ℝ)/2 + -1/2 = -2 by norm_num, Real.rpow_neg hW.le,
    Real.rpow_ofNat]
  ring

/-- The scale of the paired pointwise bound passes to the full space X.
First apply the square-integrable majorant to each column, then use Sobolev. -/
theorem radialBound_X : ∃ C > (0:ℝ), ∀ {f : Vel → Vel} {A W : ℝ}, 0 ≤ A → 0 < W →
    ContDiff ℝ ∞ f → (∀ x, ‖f x‖ ≤ A * radialBound W x ∧
      ‖fderiv ℝ f x‖ ≤ A * radialBound W x) →
    MemX f ∧ xNorm f ≤ C * A * W ^ (-(1:ℝ)/2) := by
  obtain ⟨C,hC,hS⟩ := sobolev_X
  let D := 2 * (eLpNorm radialWeight 2 volume).toReal
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨C * (3*D + 1), by positivity, fun {f A W} hA hW hf h => ?_⟩
  have hg (i : Fin 3) := radialBound_L2 (f := spatialDerivative i f)
    hA hW ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) (fun x => by
      refine ((fderiv ℝ f x).le_opNorm (axis i)).trans ?_
      rw [axis_norm, mul_one]
      exact (h x).2)
  have hm : MemX f := by
    refine ⟨hf, ?_, fun i => (hg i).1⟩
    refine (lp_comparison hA hf.continuous
      (memLp_power (by norm_num : (3:ℝ) < 2 * (6:ℝ≥0∞).toReal))
      (fun x => (h x).1.trans (mul_le_mul_of_nonneg_left ?_ hA))).1
    exact mul_le_of_le_one_left (Real.rpow_nonneg (bracket_pos x).le _) (min_le_left _ _)
  refine ⟨hm, (hS f hm).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => (hg i).2) hC.le).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  change C * (3 * (D * A * W ^ (-(1:ℝ)/2))) ≤ _
  linarith only [show 0 ≤ C * A * W ^ (-(1:ℝ)/2) by positivity]

end BoltzmannBlowup.Fluid.GaussianPulse.Paired
