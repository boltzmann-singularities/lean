module

public import Landau.Focusing.Scale
public import Landau.Singularity.Symmetry
public import Mathlib.Analysis.Calculus.LHopital

/-!
# Integrating the two endpoint derivative laws

For a velocity slice one integrates a derivative linear to leading
order. For the spatial slice one integrates the extra square root of
a logarithm in `eq:cusp`. The normalising primitive in the latter
calculation is exactly the scale used for the remaining time in §4.5.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Landau.Singularity
open Focusing

/-- The quadratic term at a stationary point from the derivative of
the first derivative. -/
theorem quadratic_limit {f : ℝ → ℝ} {a : ℝ} (hd : Differentiable ℝ f)
    (h₁ : deriv f 0 = 0) (h₂ : HasDerivAt (deriv f) a 0) :
    Tendsto (fun r => (f r - f 0) / r ^ 2) (𝓝[>] 0) (𝓝 (a / 2)) := by
  have hf (r : ℝ) : HasDerivAt (fun t => f t - f 0) (deriv f r) r :=
    (hd r).hasDerivAt.sub_const _
  have hg (r : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id' r).fun_pow 2
  have ha : Tendsto (fun r => deriv f r / r) (𝓝[>] 0) (𝓝 a) := by
    simpa [slope_fun_def_field, h₁] using (hasDerivAt_iff_tendsto_slope_left_right.mp h₂).2
  refine HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall hf) (Eventually.of_forall hg)
    ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (mul_pos zero_lt_two (show 0 < r from hr)).ne'
  · simpa using ((hd.continuous.tendsto 0).sub_const (f 0)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.pow 2
  · exact (ha.div_const 2).congr (fun r => by ring)

/-- Ratio of the derivative of the cusp time to the cusp size. -/
def cuspFactor (r : ℝ) : ℝ := 2 - (2 * log (1 / r))⁻¹

/-- Differentiating the remaining time scale in the cusp proof. -/
theorem cuspTime_deriv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt cuspTime (cuspSize r * cuspFactor r) r := by
  have hlog : HasDerivAt (fun x : ℝ => log (1 / x)) (-r⁻¹) r := by
    simp only [one_div, log_inv]
    exact (hasDerivAt_log hr.1.ne').neg
  have hl := log_pos_of_small hr
  have hs := sqrt_pos.mpr hl
  have hp := hr.1
  refine (((hasDerivAt_id' r).fun_pow 2).fun_mul (hlog.sqrt hl.ne')).congr_deriv ?_
  simp only [cuspSize, cuspFactor, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp
  nlinarith [sq_sqrt hl.le]

/-- The logarithm changes the quadratic derivative factor by o(1). -/
theorem tendsto_cuspFactor : Tendsto cuspFactor (𝓝[>] 0) (𝓝 2) := by
  have h := (tendsto_log_inv.const_mul_atTop zero_lt_two).inv_tendsto_atTop.const_sub (2 : ℝ)
  rwa [sub_zero] at h

/-- Recover the spatial increment from the gradient cusp, with its
exact half factor. -/
theorem cusp_primitive_limit {f : ℝ → ℝ} {a : ℝ} (hd : Differentiable ℝ f)
    (h : Tendsto (fun r => deriv f r / cuspSize r) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun r => (f r - f 0) / cuspTime r) (𝓝[>] 0) (𝓝 (a / 2)) := by
  have hf (r : ℝ) : HasDerivAt (fun t => f t - f 0) (deriv f r) r :=
    (hd r).hasDerivAt.sub_const _
  refine HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall hf)
    (g' := fun r => cuspSize r * cuspFactor r) ?_ ?_ ?_
    (tendsto_cuspTime.mono_right nhdsWithin_le_nhds) ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    exact cuspTime_deriv hr
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      tendsto_cuspFactor.eventually (lt_mem_nhds zero_lt_two)] with r hr hp
    exact (mul_pos (cuspSize_pos hr) hp).ne'
  · simpa using ((hd.continuous.tendsto 0).sub_const (f 0)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · exact (h.div tendsto_cuspFactor two_ne_zero).congr fun _ => (div_mul_eq_div_div _ _ _).symm

/-- A one-sided radial limit on a unit ray determines the unrestricted
punctured limit on the three-dimensional slice. -/
theorem radial_limit {F : Vel → ℝ} {G : ℝ → ℝ} {a : ℝ} (hr : Function.IsRadial F)
    (h : Tendsto (fun r : ℝ => (F (r • basisVec 0) - F 0) / G r) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun x => (F x - F 0) / G ‖x‖) (𝓝[≠] 0) (𝓝 a) := by
  refine (h.comp tendsto_norm_nhdsNE_zero).congr fun x => ?_
  have he : ‖‖x‖ • basisVec 0‖ = ‖x‖ := by simp [norm_smul]
  simp only [Function.comp_apply, hr he]

end Landau.Singularity
