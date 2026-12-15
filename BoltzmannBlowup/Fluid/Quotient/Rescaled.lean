module

public import BoltzmannBlowup.Fluid.Quotient.Inverse
public import BoltzmannBlowup.Fluid.Current.Moments

/-!
# The rescaled density on a fixed ball

In `th:main` (iv), joint continuity of the density through the focus
and its normalisation at the origin imply local uniform convergence
to one. In the spatial derivative of the rescaled error, the factor
ℓ compensates the weak singularity in `eq:rho`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Velocity

variable {ε T U : ℝ} {F : Gas}

/-- Rescaling of the density in the focusing coordinates, without a prefactor. -/
def density (T : ℝ) (F : Gas) (t : ℝ) (x : Vel) : ℝ := rho F t (ell T t • x)

/-- Smoothness of each density slice is preserved by rescaling. -/
theorem density_smooth {t : ℝ} (hs : ContDiff ℝ ∞ (rho F t)) (T : ℝ) :
    ContDiff ℝ 1 (density T F t) :=
  (hs.of_le (by simp)).comp (contDiff_id.const_smul _)

/-- Strict positivity of the velocity integral, prior to rescaling. -/
theorem rho_pos {t : ℝ} (hs : Current.Slice F t)
    (hp : ∀ x v, 0 < F t x v) (x : Vel) : 0 < rho F t x :=
  integral_pos_of_integrable_nonneg_ne_zero
    (hs.phase.continuous.comp (continuous_const.prodMk continuous_id))
    (hs.mass_integrable x) (fun v => (hp x v).le) (hp x 0).ne'

/-- Uniform convergence in the scaled variables is a consequence of
joint continuity at the focus. -/
theorem density_limit (hT : 0 < T) (hU : T ≤ U)
    (hd : ContinuousOn (Function.uncurry (rho F)) (Icc 0 U ×ˢ univ))
    (h₀ : rho F T 0 = 1) (R : ℝ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ t in 𝓝[<] T, ∀ x, ‖x‖ ≤ R → |density T F t x - 1| ≤ η := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp
    (hd (x := (T, 0)) ⟨⟨hT.le, hU⟩, mem_univ _⟩) η hη
  have ht : Tendsto (fun t => ell T t * R) (𝓝[<] T) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [ell, sub_self, Real.sqrt_zero, zero_mul] using
      (show Continuous (fun t => ell T t * R) by unfold ell; fun_prop).tendsto T
  filter_upwards [eventually_before hT,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds T hδ), ht.eventually_lt_const hδ]
    with t ht hδ₁ hδ₂
  intro x hx
  have he : dist (t, ell T t • x) (T, (0 : Vel)) < δ := by
    have hp : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hδ₁, ?_⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hp.le]
    exact (mul_le_mul_of_nonneg_left hx hp.le).trans_lt hδ₂
  have hb := h ⟨⟨ht.1, ht.2.le.trans hU⟩, mem_univ _⟩ he
  simpa only [Function.uncurry_apply_pair, Real.dist_eq, h₀, density] using hb.le

/-- The differentiated density error, after position rescaling, vanishes
at rate \((T-t)^{7/16}\). -/
theorem density_cost (T : ℝ) :
    Tendsto (fun t => ell T t * timeScale T t ^ (-(1 : ℝ) / 16)) (𝓝[<] T) (𝓝 0) := by
  have hd : Tendsto (fun t => T - t) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := T) (f := 𝓝[<] T)).sub nhdsWithin_le_nhds
  have h := hd.rpow_const (p := (7 : ℝ) / 16) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num : (7 : ℝ) / 16 ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hd.eventually_lt_const zero_lt_one] with t ht h₁
  have hp : 0 < T - t := sub_pos.mpr ht
  rw [ell, Real.sqrt_eq_rpow, timeScale, abs_of_pos hp, min_eq_right h₁.le,
    ← Real.rpow_add hp]
  norm_num

end BoltzmannBlowup.Fluid.Velocity
