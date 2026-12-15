module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Point
public import BoltzmannBlowup.Fluid.Space.Sobolev

/-!
# The fourth-power bound in the H² product estimate

For the mixed first derivatives in §2 (`sec:regular`, `eq:approx`),
`fourth` deduces the scalar H¹ into L⁴ embedding from the homogeneous
Sobolev inequality and Cauchy–Schwarz. Together with the pointwise
estimate this gives the product bound for every distribution of at most
two derivatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

open scoped NNReal

variable {u w : Vel → ℝ} {A : ℝ}

/-- Constant in the homogeneous three-dimensional H¹ into L⁶ estimate,
using coordinate derivatives. -/
def sixConstant : ℝ :=
  3 * (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Vel) 2 : ℝ)

/-- Nonnegativity of the homogeneous embedding constant. -/
theorem six_nonneg : 0 ≤ sixConstant := by unfold sixConstant; positivity

private theorem gradient_bound (hu : Test u) :
    eLpNorm (fderiv ℝ u) 2 volume ≤ ∑ i, eLpNorm (D i u) 2 volume := by
  let g (i : Idx) (x : Vel) := ‖D i u x‖
  have hb : eLpNorm (fderiv ℝ u) 2 volume ≤ eLpNorm (∑ i, g i) 2 volume := by
    refine eLpNorm_mono (hu.smooth.continuous_fderiv (by simp)).aestronglyMeasurable
      fun x => ?_
    rw [Finset.sum_apply,Real.norm_eq_abs]
    exact (norm_le_sum_axis (fderiv ℝ u x)).trans (le_abs_self _)
  refine (hb.trans (eLpNorm_sum_le (by norm_num))).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (test_mem (hu.coord i)).aestronglyMeasurable

/-- Homogeneous Sobolev inequality in terms of three bounds on squared derivatives. -/
theorem six (hu : Test u) (hd : ∀ i, (∫ x, D i u x ^ 2) ≤ A) :
    (eLpNorm u 6 volume).toReal ≤ sixConstant * Real.sqrt A := by
  let c := SNormLESNormFDerivOfEqConst ℝ (volume : Measure Vel) 2
  have hs : eLpNorm u 6 volume ≤ (c : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 2 volume := by
    have h := eLpNorm_le_eLpNorm_fderiv_of_eq volume (hu.smooth.of_le (by simp)) hu.compact
      (p := (2 : ℝ≥0)) (p' := (6 : ℝ≥0)) (by norm_num)
      (by simp [Vel]) (by norm_num [Vel])
    norm_num at h
    exact h
  have hm (i : Idx) (_ : i ∈ Finset.univ) := (test_mem (hu.coord i)).eLpNorm_ne_top
  have hfin := ENNReal.sum_ne_top.mpr hm
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ne_top_of_le_ne_top hfin (gradient_bound hu))) hs
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at h
  have hd' (i : Idx) : size (D i u) ≤ Real.sqrt A := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_size (test_mem (hu.coord i))]
    exact hd i
  have hb := ENNReal.toReal_mono hfin (gradient_bound hu)
  rw [ENNReal.toReal_sum hm] at hb
  have hh := hb.trans (Finset.sum_le_sum fun i _ => hd' i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  refine h.trans ((mul_le_mul_of_nonneg_left hh c.coe_nonneg).trans_eq ?_)
  change (c:ℝ) * _ = 3 * (c:ℝ) * Real.sqrt A
  norm_num
  ring

private theorem cube_norm (hu : Test u) :
    Spectral.size volume (fun x => u x ^ 3) = (eLpNorm u 6 volume).toReal ^ 3 := by
  have hm : MemLp u 6 volume := hu.smooth.continuous.memLp_of_hasCompactSupport hu.compact
  have hs : (eLpNorm u 6 volume).toReal ^ (6:ℝ≥0∞).toReal =
      ∫ x, ‖u x‖ ^ (6:ℝ≥0∞).toReal := by
    rw [real_eLpNorm_eq hm (by norm_num) (by norm_num),Real.rpow_inv_rpow
      (integral_nonneg fun _ => by positivity) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_ofNat] at hs
  unfold Spectral.size
  have he (x : Vel) : (u x ^ 3) ^ 2 = ‖u x‖ ^ 6 := by
    rw [Real.norm_eq_abs,show (6:ℕ) = 2*3 from rfl,pow_mul,sq_abs]
    ring
  simp_rw [he]
  rw [← hs,show (6:ℕ) = 3*2 from rfl,pow_mul,Real.sqrt_sq (by positivity)]

/-- Products of two test functions are tests. -/
theorem test_mul (hu : Test u) (hw : Test w) : Test (fun x => u x * w x) :=
  ⟨hu.smooth.mul hw.smooth,hu.compact.mul_right⟩

/-- The H¹ into L⁴ inequality, with A bounding all squared H¹ terms. -/
theorem fourth (hu : Test u) (h₀ : (∫ x, u x ^ 2) ≤ A)
    (hd : ∀ i, (∫ x, D i u x ^ 2) ≤ A) :
    (∫ x, u x ^ 4) ≤ sixConstant ^ 3 * A ^ 2 := by
  have hA := (integral_nonneg fun _ => sq_nonneg _).trans h₀
  have hm : MemLp (fun x => u x ^ 3) 2 volume := by
    simpa only [pow_succ,pow_zero,one_mul] using test_mem (test_mul (test_mul hu hu) hu)
  have hc := Spectral.pair_le (test_mem hu) hm
  rw [cube_norm hu] at hc
  have h := (le_abs_self _).trans hc
  have hf : Spectral.size volume u ≤ Real.sqrt A := Real.sqrt_le_sqrt h₀
  simp_rw [show ∀ x : ℝ, x * x ^ 3 = x ^ 4 from fun x => by ring] at h
  refine h.trans ((mul_le_mul hf (pow_le_pow_left₀ ENNReal.toReal_nonneg (six hu hd) 3)
    (by positivity) (by positivity)).trans_eq ?_)
  rw [mul_pow,mul_left_comm,← pow_succ',show (3:ℕ)+1 = 2*2 from rfl,pow_mul,Real.sq_sqrt hA]

end BoltzmannBlowup.Fluid.H2
