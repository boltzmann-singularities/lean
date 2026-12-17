module

public import BoltzmannSoft.Plane.Characteristics.Line
public import BoltzmannSoft.Plane.Characteristics.Velocity

/-!
# Time integration for planar relative velocities

For `eq:line` (2.1) in §2.1, `gaussian_line_decay` obtains a negative
power from the partner Gaussian. At γ ≤ −1 the length of the interval
controls the small-speed region. The joint integrands `lineLoss` and
`lineGain` are integrated first in time at a fixed relative velocity.
The Fubini argument is adapted from the focusing branch of
boltzmann-singularities/lean.
This is the two-dimensional case in Remark 4 (Dimension two).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

namespace BoltzmannSoft.Plane

/-- Change the order of integration in the characteristic estimate.
The time fibres are continuous and have a common integrable majorant
after time integration. -/
theorem line_integral_transfer_on (T : ℝ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {F : Ω × ℝ → ℝ} {B : Ω → ℝ} (hm : Measurable F)
    (hn : ∀ z, 0 ≤ F z) (hc : ∀ w : Ω, Continuous (fun s : ℝ => F (w, s)))
    (hi : Integrable B μ)
    (hb : ∀ᵐ w ∂μ, (∫ s in Icc (0 : ℝ) T, F (w, s)) ≤ B w) :
    Integrable F (μ.prod (volume.restrict (Icc 0 T))) ∧
    IntegrableOn (fun s => ∫ w, F (w, s) ∂μ) (Icc 0 T) ∧
    (∫ s in Icc (0 : ℝ) T, ∫ w, F (w, s) ∂μ) ≤ ∫ w, B w ∂μ :=
  Uniform.line_integral_transfer_on T hm hn hc hi hb

/-- Loss integrand along the characteristic ending at (t,x,v). -/
def lineLoss (k : Kernel) (t : ℝ) (x v : Vel) (z : Vel × ℝ) : ℝ :=
  ‖v - z.1‖ ^ k.γ * envelope k z.2 (flight t z.2 x v) z.1

/-- Gain integrand along the characteristic ending at (t,x,v). -/
def lineGain (k : Kernel) (t : ℝ) (x v : Vel) (p : CollisionSpace × ℝ) : ℝ :=
  gainTerm k (envelope k p.2 (flight t p.2 x v)) (envelope k p.2 (flight t p.2 x v)) v p.1

/-- The velocity diagonal is negligible even with the angular variable present. -/
theorem collision_ae_ne (v : Vel) : ∀ᵐ z ∂collisionMeasure, z.1 ≠ v := by
  change ∀ᵐ z ∂(volume : Measure Vel).prod scattering, z.1 ≠ v
  exact Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne v)

/-- A single power estimate on the time integral. The whole-line
projection bound suffices in the entire global range. -/
theorem gaussian_line_decay (k : Kernel) {T κ : ℝ} (hT : inTime k T) (hκ : 0 < κ)
    (hu : κ < min 1 (degree k)) (Y u : Vel) (hne : u ≠ 0) :
    (∫ s : ℝ in Icc 0 T, Real.exp (-‖Y + (1 - s) • u‖ ^ 2)) ≤
      lineTimeCost k.γ k.T * ‖u‖ ^ (-lineExponent k.γ κ) :=
  Uniform.gaussian_line_decay (γ₀ := -1) (γ := k.γ) (L := k.T) (T := T)
    (by linarith only [k.two_le]) hT hκ (lt_min_iff.mp hu).1 Y u hne

open LineEstimate

/-- Integrate the loss of the Gaussian envelope at a fixed partner velocity. -/
theorem lineLoss_partner_on (k : Kernel) {T κ : ℝ} (hT : inTime k T) (hκ : 0 < κ)
    (hu : κ < min 1 (degree k)) (t : ℝ) (x v w : Vel) (hw : w ≠ v) :
    (∫ s in Icc (0 : ℝ) T, lineLoss k t x v (w,s)) ≤
      lineTimeCost k.γ k.T * lossWeight k (lineExponent k.γ κ) v w := by
  have h := gaussian_line_decay k hT hκ hu (focusY t x v) (w - v) (sub_ne_zero.mpr hw)
  simp only [lineLoss, envelope, partner_on_line, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (profile_pos k w).le)
    (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
  rw [norm_sub_rev w v, lossWeight, Real.rpow_sub hr, Real.rpow_neg hr.le]
  ring

/-- Integrate the gain of the Gaussian envelope at fixed partner and angle.
Conservation of energy leaves the incoming Gaussian unchanged. -/
theorem lineGain_partner_on (k : Kernel) {T κ : ℝ} (hT : inTime k T) (hκ : 0 < κ)
    (hu : κ < min 1 (degree k)) (t : ℝ) (x v : Vel) (z : CollisionSpace) (hz : z.1 ≠ v) :
    (∫ s in Icc (0 : ℝ) T, lineGain k t x v (z,s)) ≤
      lineTimeCost k.γ k.T * Real.exp (-‖focusY t x v‖ ^ 2) *
        gainWeight k (lineExponent k.γ κ) v z := by
  have hσ : ‖z.2.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.2.property
  have hg (s : ℝ) := gain_on_line k t s x v z.1 z.2.val hσ
  have h := gaussian_line_decay k hT hκ hu (focusY t x v) (z.1 - v) (sub_ne_zero.mpr hz)
  simp only [lineGain, gainTerm, hg, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
      (mul_nonneg (profile_pos k _).le (profile_pos k _).le))
    (collisionWeight_nonneg k _ _)).trans_eq ?_
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  rw [norm_sub_rev z.1 v, gainWeight, collisionWeight, Real.rpow_sub hr, Real.rpow_neg hr.le]
  ring

end BoltzmannSoft.Plane
