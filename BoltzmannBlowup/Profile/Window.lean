module

public import BoltzmannBlowup.Profile.Polar
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The finite annulus in the proof of (2.9)

In §2.7, `eq:profile`, replacing the speed by its value at zero
observing velocity leaves a radial multiplier. The substitution
r = τ^(−z) sends 0 < z < 2 to the interior of the middle annulus.
Its endpoints have zero radial measure. The angular measure in
`window_rescaling` is ordinary surface area.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric

namespace BoltzmannBlowup

/-- For a bounded observer the absolute error in the speed factor is
at most one, including w = 0 and both endpoint kernels. -/
theorem relative_speed_error_le_one (k : Kernel) {v : Vel} (hv : ‖v‖ ≤ 1) (w : Vel) :
    |‖v - w‖ ^ k.γ - ‖w‖ ^ k.γ| ≤ 1 := by
  have h₁ := (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le v w) k.nonneg).trans
    (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) k.nonneg k.le_one)
  have hw : ‖w‖ ≤ ‖v - w‖ + ‖v‖ := by
    simpa only [sub_sub_cancel, add_comm] using norm_sub_le v (v - w)
  have h₂ := (Real.rpow_le_rpow (norm_nonneg _) hw k.nonneg).trans
    (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) k.nonneg k.le_one)
  have h₃ := Real.rpow_le_one (norm_nonneg _) hv k.nonneg
  exact abs_le.mpr ⟨by linarith only [h₂, h₃], by linarith only [h₁, h₃]⟩

/-- The closed middle annulus in the truncation estimate of §2.7. -/
def radialWindow (τ : ℝ) : Set Vel :=
  {w | ‖w‖ ∈ Icc (1 : ℝ) ((τ ^ 2)⁻¹)}

/-- The annulus is a Borel set. -/
theorem measurable_radialWindow (τ : ℝ) : MeasurableSet (radialWindow τ) :=
  measurable_norm measurableSet_Icc

/-- Polar integration on the annulus alone. -/
theorem velocity_window_polar {g : Vel → ℝ} {τ : ℝ}
    (hg : IntegrableOn g (radialWindow τ)) :
    (∫ w in radialWindow τ, g w) = ∫ r in Icc (1 : ℝ) ((τ ^ 2)⁻¹), r ^ 2 *
      ∫ ω : Ray, g (r • ω.val) ∂(volume : Measure Vel).toSphere := by
  let σ := (volume : Measure Vel).toSphere
  let J := Icc (1 : ℝ) ((τ ^ 2)⁻¹)
  let G := fun r : ℝ => r ^ 2 * ∫ ω : Ray, g (r • ω.val) ∂σ
  rw [← integral_indicator (measurable_radialWindow τ),
    velocity_polar ((integrable_indicator_iff (measurable_radialWindow τ)).mpr hg)]
  have hsub : J ⊆ Ioi (0 : ℝ) := fun _ hr => zero_lt_one.trans_le hr.1
  have hj : MeasurableSet J := measurableSet_Icc
  have he : (∫ r in Ioi (0 : ℝ), J.indicator G r) = ∫ r in J, G r := by
    rw [setIntegral_indicator hj, inter_eq_self_of_subset_right hsub]
  refine Eq.trans (b := ∫ r in Ioi (0 : ℝ), J.indicator G r) ?_ he
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hw (ω : Ray) : r • ω.val ∈ radialWindow τ ↔ r ∈ J := by
    have hn : ‖ω.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using ω.property
    simp only [radialWindow, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      hn, mul_one, J]
  by_cases h : r ∈ J
  · rw [indicator_of_mem h]
    unfold G
    refine congrArg (fun a : ℝ => r ^ 2 * a) (integral_congr_ae (ae_of_all _ fun ω => ?_))
    exact indicator_of_mem ((hw ω).mpr h) _
  · have hz (ω : Ray) :
        (radialWindow τ).indicator g (r • ω.val) = 0 :=
      indicator_of_notMem (mt (hw ω).mp h) _
    simp only [hz, integral_zero, mul_zero, indicator_of_notMem h]

/-- The derivative of the radial change of variables has the factor
Λ = log(1/τ), giving the logarithmic power in (2.9). -/
theorem integral_log_scale {τ : ℝ} (ht : 0 < τ) (ht' : τ < 1) (g : ℝ → ℝ) :
    (∫ r in Icc (1 : ℝ) ((τ ^ 2)⁻¹), g r) =
      ∫ z in Ioo (0 : ℝ) 2, (Real.log (τ⁻¹) * τ ^ (-z)) * g (τ ^ (-z)) := by
  let r := fun z : ℝ => τ ^ (-z)
  let D := fun z : ℝ => Real.log (τ⁻¹) * τ ^ (-z)
  have hd (z : ℝ) : HasDerivAt r (D z) z := by
    simpa only [r, D, Real.log_inv, mul_neg_one, Pi.neg_apply] using
      HasDerivAt.const_rpow ht (hasDerivAt_id' z).neg
  have hp (z : ℝ) : 0 ≤ D z := by
    unfold D
    rw [Real.log_inv]
    exact mul_nonneg (neg_pos.mpr (Real.log_neg ht ht')).le (Real.rpow_nonneg ht.le _)
  have h := integral_Icc_deriv_smul_of_deriv_nonneg (f := r) (f' := D) (g := g)
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => hd z) (fun z _ => hp z) (by norm_num : (0 : ℝ) ≤ 2)
  have hr : r 2 = (τ ^ 2)⁻¹ := by
    unfold r
    rw [Real.rpow_neg ht.le, Real.rpow_two]
  rw [show r 0 = 1 by simp [r], hr] at h
  simp only [smul_eq_mul] at h
  exact h.symm.trans (setIntegral_congr_set Ioo_ae_eq_Icc).symm

private theorem rescale_algebra (k : Kernel) {r L U : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hU : 0 ≤ U) (d I : ℝ) :
    L * r * (r ^ 2 * ((r ^ k.γ * (d *
      (1 / (U ^ degree k * Real.log (Real.exp 1 + U) ^ (9 / 10 : ℝ))))) * I)) =
      d * L ^ (1 - 9 / 10 : ℝ) *
        (I * ((r / U) ^ degree k *
          (L / Real.log (Real.exp 1 + U)) ^ (9 / 10 : ℝ))) := by
  have hlog := Real.log_nonneg
    (le_add_of_le_of_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one).le hU)
  have hpow : r ^ degree k = r ^ 3 * r ^ k.γ := by
    rw [degree, Real.rpow_add hr, Real.rpow_ofNat]
  have hl : L ^ (1 - 9 / 10 : ℝ) * L ^ (9 / 10 : ℝ) = L := by
    rw [← Real.rpow_add hL, sub_add_cancel, Real.rpow_one]
  rw [Real.div_rpow hr.le hU, Real.div_rpow hL.le hlog, hpow]
  conv_lhs => lhs; lhs; rw [← hl]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The window in velocity space equals the rescaled middle integral
times ε Λ^(1−q) exactly, before taking the limit. -/
theorem window_rescaling (k : Kernel) (f : Gas) {d τ : ℝ} (hd : 0 < d)
    (ht : 0 < τ) (ht' : τ < 1) (b : ℝ) (j : ℕ) (t : ℝ → ℝ) (v : ℝ → Vel)
    (hi : IntegrableOn (fun w => speed k w * f (t τ) (parallelPoint b j τ (t τ) (v τ)) w)
      (radialWindow τ)) :
    (∫ w in radialWindow τ, speed k w * f (t τ) (parallelPoint b j τ (t τ) (v τ)) w) =
      profileScale d τ * ∫ z in Ioo (0 : ℝ) 2, rescaledIntegrand k f d b j t v τ z := by
  rw [velocity_window_polar hi, integral_log_scale ht ht', ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
  let r := τ ^ (-z)
  let X := parallelPoint b j τ (t τ) (v τ)
  let U := rescaledBracket τ z
  let B := 1 / (U ^ degree k * Real.log (Real.exp 1 + U) ^ (9 / 10 : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hL : 0 < Real.log (τ⁻¹) := by
    rw [Real.log_inv]
    exact neg_pos.mpr (Real.log_neg ht ht')
  have he (ω : Ray) : speed k (r • ω.val) * f (t τ) X (r • ω.val) =
      (r ^ k.γ * (d * B)) * normalisedRay k f d b j t v τ z ω := by
    have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
    have hn : ‖r • ω.val‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hω, mul_one]
    have heB : profile k (r • ω.val) = B := by
      unfold profile bracket
      rw [hn]
      rfl
    change speed k (r • ω.val) * f (t τ) X (r • ω.val) =
      (r ^ k.γ * (d * B)) * (f (t τ) X (r • ω.val) / (d * profile k (r • ω.val)))
    rw [speed, hn, ← heB, mul_assoc,
      mul_div_cancel₀ _ (mul_pos hd (profile_pos k _)).ne']
  have ha : (∫ ω : Ray, speed k (r • ω.val) * f (t τ) X (r • ω.val)
      ∂(volume : Measure Vel).toSphere) =
      (r ^ k.γ * (d * B)) *
        ∫ ω : Ray, normalisedRay k f d b j t v τ z ω ∂(volume : Measure Vel).toSphere := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ he)
  rw [ha]
  exact rescale_algebra k hr hL (show 0 ≤ U from Real.sqrt_nonneg _) d _

end BoltzmannBlowup
