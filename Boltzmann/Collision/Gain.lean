module

public import Boltzmann.Collision.Rotation
public import Boltzmann.Collision.Exchange
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The gain at a fixed angle

In §2 (`eq:change` (2.1)), `lintegral_gain` gives the change of variables
for a nonnegative measurable function of the relative speed, the
initial partner and the two outgoing velocities. There is no need to
assume a priori finiteness of the collision rate. We use the full
rotational invariance of frames followed by radial scaling.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Metric
open scoped ENNReal Real

/-- The four data to which the gain integrand is applied. -/
abbrev GainData := ℝ × Vel × Vel × Vel

/-- Input parametrisation by partner and azimuth. -/
def incoming (v : Vel) (ρ : ℝ) (w ω : Vel) : GainData :=
  let σ := scatter (NormedSpace.normalize (v - w)) ρ ω
  (‖v - w‖, w, postV v w σ, postW v w σ)

/-- Output parametrisation in Carleman's variables. -/
def outgoing (v : Vel) (ρ : ℝ) (z ω : Vel) : GainData :=
  let q := (‖z - v‖ * ρ) • ω
  (‖z - v‖ * stretch ρ, z + q, v + q, z)

/-- Joint measurability with respect to both velocities and both angles. -/
theorem measurable_incoming :
    Measurable (fun p : Vel × ℝ × Vel × Vel => incoming p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold incoming scatter NormedSpace.normalize postV postW
  fun_prop

/-- Measurability of the new variables. -/
theorem measurable_outgoing :
    Measurable (fun p : Vel × ℝ × Vel × Vel => outgoing p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold outgoing stretch
  fun_prop

/-- The speed, partner and both outgoing velocities agree pointwise
after the half-angle change of frame. -/
theorem incoming_eq_outgoing (v : Vel) (ρ : ℝ) {r : ℝ} (hr : 0 < r)
    {p : Vel × Vel} (hp : p ∈ frames) :
    incoming v ρ (v - (stretch ρ * r) • p.1) p.2 =
      outgoing v ρ (v + r • (gainFrame ρ p).1) (gainFrame ρ p).2 := by
  have hR := mul_pos (stretch_pos ρ) hr
  have hg : gainFrame ρ p ∈ frames := by
    apply mixFrame_mem _ hp
    rw [neg_sq, div_pow, neg_sq, inv_pow, stretch_sq]
    have : 0 < 1 + ρ ^ 2 := by positivity
    field_simp
  obtain ⟨hv, hw⟩ := post_gainFrame v ρ hr hp
  have hm := collision_momentum v (v - (stretch ρ * r) • p.1) (scatter p.1 ρ p.2)
  rw [hv, hw] at hm
  unfold incoming outgoing
  dsimp only
  rw [sub_sub_cancel, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le, hp.1,
    mul_one, norm_smul, Real.norm_of_nonneg hr.le, hg.1, mul_one,
    NormedSpace.normalize_smul_of_pos hR, NormedSpace.normalize_eq_self_of_norm_eq_one hp.1,
    hv, hw, mul_comm (stretch ρ) r]
  have he : v - (stretch ρ * r) • p.1 =
      v + r • (gainFrame ρ p).1 + (r * ρ) • (gainFrame ρ p).2 := by
    apply add_left_cancel (a := v)
    rw [← hm]
    abel
  rw [mul_comm (stretch ρ) r] at he
  rw [he]

/-- Centring a measurable integral at v and taking v−w as the polar variable. -/
theorem lintegral_partner_sub (v : Vel) {F : Vel → Vel → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ w : Vel, ∫⁻ ω, F w ω ∂azimuth (v - w)) =
      ENNReal.ofReal (4 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
        ∫⁻ b, F (v - r • b.1) b.2 ∂frameLaw := by
  have hm : Measurable (fun w => ∫⁻ ω, F w ω ∂azimuth (v - w)) :=
    measurable_lintegral_azimuth (by fun_prop) hF
  rw [← (Measure.measurePreserving_sub_left volume v).lintegral_comp hm]
  simp only [sub_sub_cancel]
  exact lintegral_polar_frame (F := fun h ω => F (v - h) ω)
    (hF.comp (show Measurable (fun p : Vel × Vel => (v - p.1, p.2)) by fun_prop))

/-- Centring the integral in the outgoing coordinates. -/
theorem lintegral_partner_add (v : Vel) {F : Vel → Vel → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ z : Vel, ∫⁻ ω, F z ω ∂azimuth (z - v)) =
      ENNReal.ofReal (4 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
        ∫⁻ b, F (v + r • b.1) b.2 ∂frameLaw := by
  have hm : Measurable (fun z => ∫⁻ ω, F z ω ∂azimuth (z - v)) :=
    measurable_lintegral_azimuth (by fun_prop) hF
  rw [← (measurePreserving_add_left volume v).lintegral_comp hm]
  simp only [add_sub_cancel_left]
  exact lintegral_polar_frame (F := fun h ω => F (v + h) ω)
    (hF.comp (show Measurable (fun p : Vel × Vel => (v + p.1, p.2)) by fun_prop))

/-- Polar scaling producing the power c⁻³ in `eq:change`. -/
theorem polar_dilate {D : ℝ} (hD : 0 < D) (F : ℝ → ℝ≥0∞) :
    (∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (R ^ 2) * F R) =
      ENNReal.ofReal (D ^ 3) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * F (D * r) := by
  rw [lintegral_Ioi_dilate (fun R => ENNReal.ofReal (R ^ 2) * F R) hD,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun r => ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hD.le,
    ← ENNReal.ofReal_mul (pow_nonneg hD.le _)]
  ring_nf

private theorem lintegral_frame_scale (v : Vel) (ρ : ℝ) {f g : Vel → Vel → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (he : ∀ r : ℝ, 0 < r → ∀ b ∈ frames, f (v - (stretch ρ * r) • b.1) b.2 =
      g (v + r • (gainFrame ρ b).1) (gainFrame ρ b).2) :
    (∫⁻ w : Vel, ∫⁻ ω, f w ω ∂azimuth (v - w)) =
      ENNReal.ofReal (stretch ρ ^ 3) *
        ∫⁻ z : Vel, ∫⁻ ω, g z ω ∂azimuth (z - v) := by
  rw [lintegral_partner_sub v hf, lintegral_partner_add v hg,
    polar_dilate (stretch_pos ρ) (fun R => ∫⁻ b, f (v - R • b.1) b.2 ∂frameLaw),
    mul_left_comm]
  refine congrArg (ENNReal.ofReal (stretch ρ ^ 3) * ·) ?_
  refine congrArg (ENNReal.ofReal (4 * π) * ·) ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hm : Measurable (fun b : Vel × Vel => g (v + r • b.1) b.2) :=
    hg.comp (show Measurable (fun b : Vel × Vel => (v + r • b.1, b.2)) by fun_prop)
  rw [← (preserve_gainFrame ρ).lintegral_comp hm]
  exact congrArg (ENNReal.ofReal (r ^ 2) * ·) (lintegral_congr_ae (ae_frameLaw.mono (he r hr)))

/-- Fixed-angle Carleman identity. The same transformation handles every
nonnegative measurable integrand, even when the integrals diverge. -/
theorem lintegral_gain (v : Vel) (ρ : ℝ) {F : GainData → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w : Vel, ∫⁻ ω, F (incoming v ρ w ω) ∂azimuth (v - w)) =
      ENNReal.ofReal (stretch ρ ^ 3) *
        ∫⁻ z : Vel, ∫⁻ ω, F (outgoing v ρ z ω) ∂azimuth (z - v) := by
  refine lintegral_frame_scale v ρ (f := fun w ω => F (incoming v ρ w ω))
    (g := fun w ω => F (outgoing v ρ w ω)) ?_ ?_ ?_
  · have h : Measurable (fun p : Vel × Vel => incoming v ρ p.1 p.2) := by
      unfold incoming scatter NormedSpace.normalize postV postW
      fun_prop
    exact hF.comp h
  · have h : Measurable (fun p : Vel × Vel => outgoing v ρ p.1 p.2) := by
      unfold outgoing stretch
      fun_prop
    exact hF.comp h
  · intro r hr p hp
    exact congrArg F (incoming_eq_outgoing v ρ hr hp)

end Boltzmann
