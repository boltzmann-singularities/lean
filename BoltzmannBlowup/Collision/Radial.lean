module

public import BoltzmannBlowup.Collision.RadialChange
public import BoltzmannBlowup.Collision.RadialSphere

/-!
# The radial kernel for a single outgoing partner

For the high velocity weights discussed in Remark 3 (`rem:schwartz`),
we express the gain in (1.1), `eq:boltzmann`, in terms of the outgoing
partner z and the incoming relative speed r. The change of variables
at fixed scattering direction is followed by the uniform cosine law.
The resulting kernel on r ≥ ‖z−v‖ is 2/‖z−v‖ with the normalised
angular measure. Both `lintegral_postW` and `lintegral_postW_radial`
hold for nonnegative measurable functions even if the integrals diverge.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup

/-- The density on the outgoing half-space from the fixed-direction
change of variables, extended by zero to allow an interchange of integrals. -/
private def radialContribution (F : Vel → ℝ → ℝ≥0∞) (σ : sphere (0 : Vel) 1)
    (y : Vel) : ℝ≥0∞ :=
  if ⟪σ.val, y⟫ < 0 then
    ENNReal.ofReal (4 * ‖y‖ ^ 2 / ⟪σ.val, y⟫ ^ 2) * F y (-(‖y‖ ^ 2) / ⟪σ.val, y⟫)
  else 0

private theorem radial_contribution_measurable {F : Vel → ℝ → ℝ≥0∞}
    (hm : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (radialContribution F)) := by
  unfold Function.uncurry radialContribution
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    (Measurable.mul (by fun_prop) ?_) measurable_const
  exact hm.comp (show Measurable (fun p : sphere (0 : Vel) 1 × Vel =>
    (p.2, -(‖p.2‖ ^ 2) / ⟪p.1.val, p.2⟫)) by fun_prop)

private theorem radial_angular_integral {F : Vel → ℝ → ℝ≥0∞}
    (hm : Measurable (Function.uncurry F)) (y : Vel) :
    (∫⁻ σ, radialContribution F σ y ∂scattering) =
      ENNReal.ofReal (2 / ‖y‖) * ∫⁻ r in Ici ‖y‖, F y r := by
  by_cases hy : y = 0
  · simp [hy, radialContribution]
  have ha := norm_pos_iff.mpr hy
  let e := ‖y‖⁻¹ • y
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ha.ne']
  let G := fun t : ℝ =>
    ENNReal.ofReal (4 * ‖y‖ ^ 2 / (‖y‖ * t) ^ 2) * F y (-(‖y‖ ^ 2) / (‖y‖ * t))
  have hG : Measurable G := by
    refine Measurable.mul (by fun_prop) ?_
    exact hm.comp (show Measurable (fun t : ℝ => (y, -(‖y‖ ^ 2) / (‖y‖ * t))) by fun_prop)
  have hσ (σ : sphere (0 : Vel) 1) :
      radialContribution F σ y = (Iio 0).indicator G ⟪e, σ.val⟫ := by
    have heq : ⟪σ.val, y⟫ = ‖y‖ * ⟪e, σ.val⟫ := by
      unfold e
      rw [real_inner_smul_left, mul_inv_cancel_left₀ ha.ne', real_inner_comm]
    have hneg (t : ℝ) : ‖y‖ * t < 0 ↔ t < 0 := by
      have h : ‖y‖ * t < ‖y‖ * 0 ↔ t < 0 := mul_lt_mul_iff_of_pos_left ha
      rwa [mul_zero] at h
    simp only [radialContribution, heq, hneg, Set.indicator, mem_Iio, G]
  rw [lintegral_congr hσ, lintegral_scattering_inner he (hG.indicator measurableSet_Iio),
    setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioo, min_eq_left zero_le_one]
  exact lintegral_postW_ratio ha (F y)

private theorem shifted_postW_lintegral (v : Vel) (F : Vel → ℝ → ℝ≥0∞)
    (σ : sphere (0 : Vel) 1) :
    (∫⁻ w, F (postW v w σ.val) ‖v - w‖) =
      ∫⁻ y, radialContribution (fun u => F (v + u)) σ y := by
  have hs : ‖σ.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using σ.property
  have he (w : Vel) : postW v (v + w) σ.val =
      v + (1 / 2 : ℝ) • (w - ‖w‖ • σ.val) := by
    rw [postW, norm_sub_rev, add_sub_cancel_left]
    module
  rw [← lintegral_add_left_eq_self (fun w => F (postW v w σ.val) ‖v - w‖) v]
  simp_rw [he, norm_sub_rev v (v + _), add_sub_cancel_left]
  refine (lintegral_postW_fixed σ.val hs (fun u => F (v + u))).trans ?_
  rw [← lintegral_indicator (measurableSet_lt (by fun_prop) measurable_const)]
  exact lintegral_congr fun y => by simp only [Set.indicator, mem_ofPred_eq, radialContribution]

/-- Change of variables from the incoming partner and scattering direction
to the outgoing partner z and the incoming relative speed r. The Jacobian
after angular averaging is 2/‖z−v‖ for r ≥ ‖z−v‖. -/
theorem lintegral_postW (v : Vel) {F : Vel → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ p, F (postW v p.1 p.2.val) ‖v - p.1‖ ∂collisionMeasure) =
      ∫⁻ z, ENNReal.ofReal (2 / ‖z - v‖) * ∫⁻ r in Ici ‖z - v‖, F z r := by
  let G := fun y => F (v + y)
  have hG : Measurable (Function.uncurry G) :=
    hF.comp (show Measurable (fun p : Vel × ℝ => (v + p.1, p.2)) by fun_prop)
  let H := fun p : CollisionSpace => F (postW v p.1 p.2.val) ‖v - p.1‖
  have hH : Measurable H := by
    refine hF.comp (show Measurable (fun p : CollisionSpace =>
      (postW v p.1 p.2.val, ‖v - p.1‖)) from ?_)
    unfold postW
    fun_prop
  change (∫⁻ p, H p ∂volume.prod scattering) = _
  rw [lintegral_prod_symm' H hH]
  refine (lintegral_congr (shifted_postW_lintegral v F)).trans ?_
  rw [lintegral_lintegral_swap (radial_contribution_measurable hG).aemeasurable,
    ← lintegral_add_left_eq_self
      (fun z => ENNReal.ofReal (2 / ‖z - v‖) * ∫⁻ r in Ici ‖z - v‖, F z r) v]
  exact lintegral_congr fun y => by
    simp only [add_sub_cancel_left]
    exact radial_angular_integral hG y

/-- Radial kernel identity for the slow outgoing partner in (1.1), as used
in the comparison of velocity weights in Remark 3. All integrals are extended
nonnegative integrals, including the one on the right at the centre z = v. -/
theorem lintegral_postW_radial (v : Vel) {f : Vel → ℝ≥0∞} {R : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable f) (hR : Measurable (Function.uncurry R)) :
    (∫⁻ p, f (postW v p.1 p.2.val) * R ‖postW v p.1 p.2.val - v‖ ‖v - p.1‖
      ∂collisionMeasure) =
      ∫⁻ z, f z * (ENNReal.ofReal (2 / ‖z - v‖) * ∫⁻ r in Ici ‖z - v‖, R ‖z - v‖ r) := by
  let F := fun z r => f z * R ‖z - v‖ r
  have hF : Measurable (Function.uncurry F) :=
    (hf.comp measurable_fst).mul (hR.comp
      (show Measurable (fun p : Vel × ℝ => (‖p.1 - v‖, p.2)) by fun_prop))
  refine (lintegral_postW v hF).trans (lintegral_congr fun z => ?_)
  have hm : Measurable (R ‖z - v‖) := hR.comp
    (show Measurable (fun r : ℝ => (‖z - v‖, r)) by fun_prop)
  unfold F
  rw [lintegral_const_mul _ hm, mul_left_comm]

end BoltzmannBlowup
