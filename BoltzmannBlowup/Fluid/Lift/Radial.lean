module

public import BoltzmannBlowup.Fluid.Lift.Decay
public import BoltzmannBlowup.Collision.RadialFrame
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A radial primitive with constant central plane integrals

For §3, `sec:inverse`, `eq:lift`, the radial profile used in the
moment calculation is the derivative of a shell cut-off. Its primitive
has constant plane integral on the central slab in three dimensions.
The lemma `shell_projection` includes the velocity and spatial frequency
scalings. Only scalar axial integration is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped Real RealInnerProductSpace ENNReal ContDiff Topology

namespace BoltzmannBlowup.Fluid.Lift

/-- The squared radius will be restricted to the interval (1, 3). -/
def shellBump : ContDiffBump (2 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

/-- Radial primitive whose unscaled central plane integrals equal one. -/
def cutoff (w : Vel) : ℝ := shellBump.normed volume (‖w‖^2) / π

/-- Smoothness of the primitive. -/
theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  (shellBump.contDiff_normed.comp (contDiff_id.norm_sq ℝ)).div_const _

private theorem shellBump_range {q : ℝ} (hq : shellBump.normed volume q ≠ 0) :
    1 < q ∧ q < 3 := by
  rw [← Function.mem_support, ContDiffBump.support_normed_eq, mem_ball,
    Real.dist_eq, abs_lt] at hq
  change -1 < q - 2 ∧ q - 2 < 1 at hq
  constructor <;> linarith

/-- Localisation of the radial primitive. -/
theorem cutoff_support {w : Vel} (hw : cutoff w ≠ 0) : 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 := by
  have h := shellBump_range (q := ‖w‖^2) (fun h => hw (by rw [cutoff, h, zero_div]))
  constructor <;> nlinarith [norm_nonneg w]

/-- Compact support of the primitive. -/
theorem cutoff_compact : HasCompactSupport cutoff := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vel) 3)
  intro w hw
  rw [mem_closedBall, dist_zero_right]
  exact (cutoff_support hw).2

/-- Localisation persists for every first derivative. -/
theorem cutoff_deriv_support {w : Vel} (hw : fderiv ℝ cutoff w ≠ 0) : 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 := by
  have hs : tsupport cutoff ⊆ {w | 1 ≤ ‖w‖} ∩ {w | ‖w‖ ≤ 3} :=
    closure_minimal (fun _ h => cutoff_support h)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  exact hs (support_fderiv_subset ℝ (Function.mem_support.mpr hw))

private def planeRegion : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Ioo (-Real.sqrt p.1) (Real.sqrt p.1)}

private theorem planeRegion_measurable : MeasurableSet planeRegion :=
  (measurableSet_lt (by fun_prop) measurable_snd).inter
    (measurableSet_lt measurable_snd (by fun_prop))

private theorem radial_measure {e : Vel} (he : ‖e‖ = 1) :
    (volume : Measure Vel).map (fun w => (‖w‖^2, ⟪e,w⟫)) =
      ENNReal.ofReal π • (volume.prod volume).restrict planeRegion := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun w : Vel => (‖w‖^2, ⟪e,w⟫)) := by fun_prop
  rw [lintegral_map hf hm, lintegral_axial he (G := fun x q => f (q,x))
    (hf.comp measurable_swap), lintegral_smul_measure, smul_eq_mul,
    ← lintegral_indicator planeRegion_measurable,
    lintegral_prod _ (hf.indicator planeRegion_measurable).aemeasurable]
  congr 1
  refine lintegral_congr fun q => ?_
  rw [← lintegral_indicator measurableSet_Ioo]
  rfl

/-- The radial primitive pushes forward to Lebesgue measure on the central unit interval. -/
theorem cutoff_projection {e : Vel} (he : ‖e‖ = 1) {G : ℝ → ℂ} (hG : Continuous G)
    (hs : ∀ x, G x ≠ 0 → |x| ≤ 1) :
    (∫ w : Vel, cutoff w • G ⟪e,w⟫) = ∫ x, G x := by
  let B := fun q : ℝ => shellBump.normed volume q / π
  let F := fun p : ℝ × ℝ => B p.1 • G p.2
  have hb : Continuous B := shellBump.continuous_normed.div_const _
  have hf : Continuous F := (hb.comp continuous_fst).smul (hG.comp continuous_snd)
  have hm : Measurable (fun w : Vel => (‖w‖^2, ⟪e,w⟫)) := by fun_prop
  have hf₀ (p : ℝ × ℝ) (hp : p ∉ planeRegion) : F p = 0 := by
    by_cases h : G p.2 = 0
    · simp [F, h]
    by_cases h' : shellBump.normed volume p.1 = 0
    · simp [F, B, h']
    exfalso
    apply hp
    rw [planeRegion, mem_ofPred_eq, mem_Ioo, ← abs_lt]
    exact (hs _ h).trans_lt ((Real.lt_sqrt zero_le_one).mpr (by simpa using (shellBump_range h').1))
  have hb₁ : (∫ q, B q) = π⁻¹ := by
    rw [show B = fun q => shellBump.normed volume q / π from rfl, integral_div,
      ContDiffBump.integral_normed, one_div]
  change (∫ w : Vel, F (‖w‖^2, ⟪e,w⟫)) = _
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,
    radial_measure he, integral_smul_measure, ENNReal.toReal_ofReal Real.pi_pos.le,
    setIntegral_eq_integral_of_forall_compl_eq_zero hf₀, integral_prod_smul B G,
    hb₁, smul_smul, mul_inv_cancel₀ Real.pi_pos.ne', one_smul]

/-- Axial averaging at scale K, for a scalar transform supported on the central frequency slab. -/
theorem shell_projection {K : ℝ} (hK : 0 < K) {k : Vel} (hk : 0 < ‖k‖)
    {G : ℝ → ℂ} (hG : Continuous G) (hs : ∀ x, G x ≠ 0 → |x| ≤ K * ‖k‖) :
    (∫ z : Vel, cutoff (K⁻¹ • z) • G ⟪k,z⟫) = (K^2 / ‖k‖) • ∫ x, G x := by
  let e := ‖k‖⁻¹ • k
  have he : ‖e‖ = 1 := by
    rw [show e = _ from rfl, norm_smul_of_nonneg (inv_nonneg.mpr hk.le), inv_mul_cancel₀ hk.ne']
  let g := fun x : ℝ => G (K * ‖k‖ * x)
  have hg : Continuous g := hG.comp (by fun_prop)
  have hm : 0 < K * ‖k‖ := mul_pos hK hk
  have hs' (x : ℝ) (hx : g x ≠ 0) : |x| ≤ 1 := by
    have h := hs (K * ‖k‖ * x) hx
    rw [abs_mul, abs_of_pos hm] at h
    exact (mul_le_mul_iff_right₀ hm).mp (h.trans_eq (mul_one _).symm)
  have heq (z : Vel) : G ⟪k,z⟫ = g ⟪e, K⁻¹ • z⟫ := by
    unfold g e
    rw [real_inner_smul_right, real_inner_smul_left]
    congr 1
    field_simp
  simp_rw [heq]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun w => cutoff w • g ⟪e,w⟫) hK.le,
    cutoff_projection he hg hs', Measure.integral_comp_mul_left G (K * ‖k‖),
    abs_of_pos (inv_pos.mpr hm), smul_smul, show Module.finrank ℝ Vel = 3 by simp [Vel]]
  congr 1
  field_simp

end BoltzmannBlowup.Fluid.Lift
