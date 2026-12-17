module

public import BoltzmannSoft.Plane.Characteristics.Integration
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The characteristic estimate in the plane

Section 2.1, `eq:line` (2.1). Theorems `envelope_line_integral_on` and
`envelope_line_integral_Ici` give the normalised estimate for every
admissible decay exponent. In `envelope_loss_on_line_on` and
`envelope_gain_on_line_on` we also record product-space integrability
for the fixed exponent κ and each collision term separately. This
keeps the exceptional time one out of pointwise integrability claims.

The exhaustion of the half-line is adapted from the focusing branch
of boltzmann-singularities/lean.
This is the two-dimensional case in Remark 4 (Dimension two).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace BoltzmannSoft.Plane

open LineEstimate

private theorem constant_decay (k : Kernel) {κ : ℝ} (hκ : 0 < κ)
    (hu : κ < min 1 (degree k)) (v : Vel) :
    lineTimeCost k.γ k.T *
      (32 * (shiftCost (degree k) (lineExponent k.γ κ) * bracket v ^ (-lineExponent k.γ κ))) ≤
      lineBound k.γ k.T κ * bracket v ^ (-κ) := by
  obtain ⟨hl, _, hh⟩ := lineExponent_bounds k hκ hu
  have hs := shiftCost_pos (show degree k < 2 by unfold degree; linarith only [k.neg])
    (hκ.trans_le hl) hh
  have hb : 0 < lineBound k.γ k.T κ :=
    mul_pos (mul_pos (by norm_num) (lineTimeCost_pos k)) hs
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) (neg_le_neg hl)) hb.le)
  unfold lineBound degree
  ring

/-- Decay of the loss along any free characteristic for the full
range of exponents in (2.1). -/
theorem envelope_loss_decay_on (T : ℝ) (k : Kernel) (t : ℝ) (x v : Vel) (hT : inTime k T)
    {κ : ℝ} (hκ : 0 < κ) (hu : κ < min 1 (degree k)) :
    Integrable (lineLoss k t x v)
      ((volume : Measure Vel).prod (volume.restrict (Icc 0 T))) ∧
    IntegrableOn (fun s => loss k (envelope k) s (flight t s x v) v)
      (Icc (0 : ℝ) T) ∧
    (∫ s in Icc (0 : ℝ) T, loss k (envelope k) s (flight t s x v) v) ≤
      lineBound k.γ k.T κ * bracket v ^ (-κ) := by
  obtain ⟨hl, h₁, hh⟩ := lineExponent_bounds k hκ hu
  obtain ⟨hi, hb⟩ := loss_weight_integral k (hκ.trans_le hl) h₁ hh v
  have hm : Measurable (lineLoss k t x v) := by
    unfold lineLoss envelope profile bracket focusY flight
    fun_prop
  have hn (z : Vel × ℝ) : 0 ≤ lineLoss k t x v z :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (envelope_pos k _ _ _).le
  have hc (w : Vel) : Continuous (fun s : ℝ => lineLoss k t x v (w,s)) := by
    simp only [lineLoss, envelope, partner_on_line]
    fun_prop
  obtain ⟨hP, hI, h⟩ := line_integral_transfer_on T hm hn hc
    (hi.const_mul (lineTimeCost k.γ k.T))
    ((volume.ae_ne v).mono fun w hw => lineLoss_partner_on k hT hκ hu t x v w hw)
  rw [integral_const_mul] at h
  exact ⟨hP, hI, h.trans ((mul_le_mul_of_nonneg_left hb (lineTimeCost_pos k).le).trans
    (constant_decay k hκ hu v))⟩

/-- Decay of the gain along any free characteristic, including the
Gaussian envelope at the observation point. -/
theorem envelope_gain_decay_on (T : ℝ) (k : Kernel) (t : ℝ) (x v : Vel) (hT : inTime k T)
    {κ : ℝ} (hκ : 0 < κ) (hu : κ < min 1 (degree k)) :
    Integrable (lineGain k t x v) (collisionMeasure.prod (volume.restrict (Icc 0 T))) ∧
    IntegrableOn (fun s => gain k (envelope k) (envelope k) s (flight t s x v) v)
      (Icc (0 : ℝ) T) ∧
    (∫ s in Icc (0 : ℝ) T, gain k (envelope k) (envelope k) s (flight t s x v) v) ≤
      lineBound k.γ k.T κ * bracket v ^ (-κ) * envelope k t x v := by
  obtain ⟨hl, h₁, hh⟩ := lineExponent_bounds k hκ hu
  obtain ⟨hi, hb⟩ := gain_weight_integral k (hκ.trans_le hl) h₁ hh v
  have hm : Measurable (lineGain k t x v) := by
    have h := (measurable_collisionWeight k).comp
      (show Measurable (fun p : CollisionSpace × ℝ => (v - p.1.1, p.1.2)) by fun_prop)
    simp only [Function.comp_def] at h
    unfold lineGain gainTerm
    refine h.mul ?_
    unfold envelope profile bracket focusY flight postV postW
    fun_prop
  have hn (p : CollisionSpace × ℝ) : 0 ≤ lineGain k t x v p :=
    mul_nonneg (collisionWeight_nonneg k _ _)
      (mul_nonneg (envelope_pos k _ _ _).le (envelope_pos k _ _ _).le)
  have hc (z : CollisionSpace) : Continuous (fun s : ℝ => lineGain k t x v (z,s)) := by
    have hσ : ‖z.2.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.2.property
    have hg (s : ℝ) := gain_on_line k t s x v z.1 z.2.val hσ
    simp only [lineGain, gainTerm, hg]
    fun_prop
  obtain ⟨hP, hI, h⟩ := line_integral_transfer_on T hm hn hc
    (hi.const_mul (lineTimeCost k.γ k.T * Real.exp (-‖focusY t x v‖ ^ 2)))
    ((collision_ae_ne v).mono fun z hz => lineGain_partner_on k hT hκ hu t x v z hz)
  rw [integral_const_mul] at h
  refine ⟨hP, hI, h.trans ((mul_le_mul_of_nonneg_left hb
    (mul_nonneg (lineTimeCost_pos k).le (Real.exp_pos _).le)).trans ?_)⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (constant_decay k hκ hu v)
    (envelope_pos k t x v).le)
  unfold envelope
  ring

/-- Loss estimate with the fixed κ used in the nonlinear argument. -/
theorem envelope_loss_on_line_on (T : ℝ) (k : Kernel) (t : ℝ) (x v : Vel) (hT : inTime k T) :
    Integrable (lineLoss k t x v)
      ((volume : Measure Vel).prod (volume.restrict (Icc 0 T))) ∧
    IntegrableOn (fun s => loss k (envelope k) s (flight t s x v) v)
      (Icc (0 : ℝ) T) ∧
    (∫ s in Icc (0 : ℝ) T, loss k (envelope k) s (flight t s x v) v) ≤
      lineBound k.γ k.T (kappa k) * bracket v ^ (-kappa k) :=
  envelope_loss_decay_on T k t x v hT (kappa_pos k) (kappa_lt k)

/-- Gain estimate with the fixed κ used in the nonlinear argument. -/
theorem envelope_gain_on_line_on (T : ℝ) (k : Kernel) (t : ℝ) (x v : Vel) (hT : inTime k T) :
    Integrable (lineGain k t x v) (collisionMeasure.prod (volume.restrict (Icc 0 T))) ∧
    IntegrableOn (fun s => gain k (envelope k) (envelope k) s (flight t s x v) v)
      (Icc (0 : ℝ) T) ∧
    (∫ s in Icc (0 : ℝ) T, gain k (envelope k) (envelope k) s (flight t s x v) v) ≤
      lineBound k.γ k.T (kappa k) * bracket v ^ (-kappa k) * envelope k t x v :=
  envelope_gain_decay_on T k t x v hT (kappa_pos k) (kappa_lt k)

/-- Equation (2.1) on a finite interval. The factor two comes from
bounding the loss and the normalised gain separately. -/
theorem envelope_line_integral_on (T : ℝ) (k : Kernel) (t : ℝ) (x v : Vel) (hT : inTime k T)
    {κ : ℝ} (hκ : 0 < κ) (hu : κ < min 1 (degree k)) :
    IntegrableOn (fun s => loss k (envelope k) s (flight t s x v) v +
      gain k (envelope k) (envelope k) s (flight t s x v) v /
        envelope k s (flight t s x v) v) (Icc (0 : ℝ) T) ∧
    (∫ s in Icc (0 : ℝ) T, loss k (envelope k) s (flight t s x v) v +
      gain k (envelope k) (envelope k) s (flight t s x v) v /
        envelope k s (flight t s x v) v) ≤ 2 * lineBound k.γ k.T κ * bracket v ^ (-κ) := by
  have hW (s : ℝ) : envelope k s (flight t s x v) v = envelope k t x v := by
    rw [envelope, focus_on_line, envelope]
  obtain ⟨_,hl,hl'⟩ := envelope_loss_decay_on T k t x v hT hκ hu
  obtain ⟨_,hg,hg'⟩ := envelope_gain_decay_on T k t x v hT hκ hu
  have hd := hg.integrable.div_const (envelope k t x v)
  simp only [hW]
  refine ⟨hl.integrable.add hd, ?_⟩
  rw [integral_add hl hd, integral_div, mul_assoc 2, two_mul]
  exact add_le_add hl' ((div_le_iff₀ (envelope_pos k t x v)).mpr hg')

/-- A uniform bound on compact time intervals passes to the entire
forward half-line for nonnegative integrands. -/
theorem line_integral_Ici_of_Icc {F : ℝ → ℝ} {C : ℝ}
    (hn : ∀ s, 0 ≤ F s)
    (h : ∀ T : ℝ, 0 ≤ T → IntegrableOn F (Icc 0 T) ∧ (∫ s in Icc 0 T, F s) ≤ C) :
    IntegrableOn F (Ici 0) ∧ (∫ s in Ici 0, F s) ≤ C :=
  Uniform.line_integral_Ici_of_Icc hn h

/-- Equation (2.1) on the entire future half-line when −1 < γ.
The declared bound is independent of k.T in this range. -/
theorem envelope_line_integral_Ici (k : Kernel) (t : ℝ) (x v : Vel) (hg : -1 < k.γ)
    {κ : ℝ} (hκ : 0 < κ) (hu : κ < min 1 (degree k)) :
    IntegrableOn (fun s => loss k (envelope k) s (flight t s x v) v +
      gain k (envelope k) (envelope k) s (flight t s x v) v /
        envelope k s (flight t s x v) v) (Ici (0 : ℝ)) ∧
    (∫ s in Ici (0 : ℝ), loss k (envelope k) s (flight t s x v) v +
      gain k (envelope k) (envelope k) s (flight t s x v) v /
        envelope k s (flight t s x v) v) ≤ 2 * lineBound k.γ k.T κ * bracket v ^ (-κ) := by
  refine line_integral_Ici_of_Icc ?_ fun T _ => envelope_line_integral_on T k t x v (Or.inl hg) hκ hu
  intro s
  have hw (w : Vel) := (envelope_pos k s (flight t s x v) w).le
  exact add_nonneg
    (integral_nonneg fun w => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw w))
    (div_nonneg (gain_nonneg k v hw hw) (hw v))

end BoltzmannSoft.Plane
