module

public import BoltzmannBlowup.Collision.Geometry
public import BoltzmannBlowup.Characteristics.Line
public import BoltzmannBlowup.Characteristics.LossTail
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrated loss in (2.2)

A bound on time fibres of a nonnegative collision integrand yields an
integrable function on the product space. Fubini then gives a bound in
the order of integration used by the mild equation. The uniform tail
version is useful again for attenuation in §2.7. The exceptional time
s = 1 causes no difficulty because velocity integrability is only
asserted at almost every time. The estimates on `[0,T]` are uniform in `T`.

§2.2, `eq:line` (2.2). Main declarations `lineLoss_partner_on`, `lineLoss_tail_on` and
`envelope_loss_on_line_on`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

namespace BoltzmannBlowup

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
    (∫ s in Icc (0 : ℝ) T, ∫ w, F (w, s) ∂μ) ≤ ∫ w, B w ∂μ := by
  let ν : Measure ℝ := volume.restrict (Icc 0 T)
  have hm' : AEStronglyMeasurable F (μ.prod ν) := hm.aestronglyMeasurable
  have hI : Integrable (fun w => ∫ s, F (w, s) ∂ν) μ := by
    refine hi.mono' hm'.integral_prod_right' ?_
    filter_upwards [hb] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun s => hn (w, s)))]
    exact hw
  have hprod : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff hm').mpr ⟨Eventually.of_forall fun w => ?_, ?_⟩
    · exact (hc w).integrableOn_Icc
    · have hab (z : Ω × ℝ) : ‖F z‖ = F z := by rw [Real.norm_eq_abs, abs_of_nonneg (hn z)]
      simpa only [hab] using hI
  refine ⟨hprod, hprod.integral_prod_right, ?_⟩
  rw [← integral_prod_symm F hprod, integral_prod F hprod]
  exact integral_mono_ae hI hi hb

/-- Specialisation of `line_integral_transfer_on` to `[0,2]`. -/
theorem line_integral_transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {F : Ω × ℝ → ℝ} {B : Ω → ℝ} (hm : Measurable F)
    (hn : ∀ z, 0 ≤ F z) (hc : ∀ w : Ω, Continuous (fun s : ℝ => F (w, s)))
    (hi : Integrable B μ)
    (hb : ∀ᵐ w ∂μ, (∫ s in Icc (0 : ℝ) 2, F (w, s)) ≤ B w) :
    Integrable F (μ.prod (volume.restrict (Icc 0 2))) ∧
    IntegrableOn (fun s => ∫ w, F (w, s) ∂μ) (Icc 0 2) ∧
    (∫ s in Icc (0 : ℝ) 2, ∫ w, F (w, s) ∂μ) ≤ ∫ w, B w ∂μ :=
  line_integral_transfer_on 2 hm hn hc hi hb

/-- The collision frequency ν at any phase point of (1.1). -/
def loss (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  ∫ w : Vel, ‖v - w‖ ^ k.γ * f t x w

/-- At the origin ν specialises to the frequency in (1.3). -/
theorem loss_origin (k : Kernel) (f : Gas) (t : ℝ) :
    loss k f t 0 0 = frequency k f t := by
  simp only [loss, frequency, speed, zero_sub, norm_neg]

/-- The contribution of one partner velocity to the loss of W along
a free characteristic. -/
def lineLoss (k : Kernel) (t : ℝ) (x v : Vel) (z : Vel × ℝ) : ℝ :=
  ‖v - z.1‖ ^ k.γ * envelope k z.2 (flight t z.2 x v) z.1

/-- Estimate at a fixed partner velocity, outside the null diagonal. -/
theorem lineLoss_partner_on (T : ℝ) (k : Kernel) (t : ℝ) (x v w : Vel) (hv : w ≠ v) :
    (∫ s in Icc (0 : ℝ) T, lineLoss k t x v (w, s)) ≤
      Real.sqrt Real.pi * (‖v - w‖ ^ (k.γ - 1) * profile k w) := by
  have hp := sub_ne_zero.mpr hv
  have h := gaussian_line_bound_on T (focusY t x v) (w - v) hp
  simp only [lineLoss, envelope, partner_on_line, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (profile_pos k w).le)
    (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
  rw [norm_sub_rev w v, Real.rpow_sub_one (norm_pos_iff.mpr (sub_ne_zero.mpr hv.symm)).ne']
  exact le_of_eq (by ring)

/-- Specialisation of `lineLoss_partner_on` to `[0,2]`. -/
theorem lineLoss_partner (k : Kernel) (t : ℝ) (x v w : Vel) (hv : w ≠ v) :
    (∫ s in Icc (0 : ℝ) 2, lineLoss k t x v (w, s)) ≤
      Real.sqrt Real.pi * (‖v - w‖ ^ (k.γ - 1) * profile k w) :=
  lineLoss_partner_on 2 k t x v w hv

/-- Uniform loss and its large-partner tail along every free line. -/
theorem lineLoss_tail_on (T : ℝ) (k : Kernel) (t : ℝ) (x v : Vel) {M : ℝ} (hM : 0 < M) :
    Integrable (lineLoss k t x v)
      ((volume.restrict {w : Vel | M ≤ bracket w}).prod (volume.restrict (Icc 0 T))) ∧
    IntegrableOn (fun s => ∫ w in {w : Vel | M ≤ bracket w}, lineLoss k t x v (w, s))
      (Icc 0 T) ∧
    (∫ s in Icc (0 : ℝ) T, ∫ w in {w : Vel | M ≤ bracket w}, lineLoss k t x v (w, s)) ≤
      Real.sqrt Real.pi * (16 * Real.pi / M) := by
  have hm : Measurable (lineLoss k t x v) := by
    unfold lineLoss envelope profile bracket focusY flight
    fun_prop
  have hn (z : Vel × ℝ) : 0 ≤ lineLoss k t x v z :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg (profile_pos k _).le (Real.exp_pos _).le)
  have hc (w : Vel) : Continuous (fun s : ℝ => lineLoss k t x v (w,s)) := by
    simp only [lineLoss, envelope, partner_on_line]
    fun_prop
  obtain ⟨hi, he⟩ := loss_tail k v hM
  obtain ⟨h₁, h₂, h₃⟩ := line_integral_transfer_on T hm hn hc
    (hi.integrable.const_mul (Real.sqrt Real.pi))
    (ae_restrict_of_ae ((volume.ae_ne v).mono fun w hw => lineLoss_partner_on T k t x v w hw))
  rw [integral_const_mul] at h₃
  exact ⟨h₁, h₂, h₃.trans (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))⟩

/-- Specialisation of `lineLoss_tail_on` to `[0,2]`. -/
theorem lineLoss_tail (k : Kernel) (t : ℝ) (x v : Vel) {M : ℝ} (hM : 0 < M) :
    Integrable (lineLoss k t x v)
      ((volume.restrict {w : Vel | M ≤ bracket w}).prod (volume.restrict (Icc 0 2))) ∧
    IntegrableOn (fun s => ∫ w in {w : Vel | M ≤ bracket w}, lineLoss k t x v (w, s))
      (Icc 0 2) ∧
    (∫ s in Icc (0 : ℝ) 2, ∫ w in {w : Vel | M ≤ bracket w}, lineLoss k t x v (w, s)) ≤
      Real.sqrt Real.pi * (16 * Real.pi / M) :=
  lineLoss_tail_on 2 k t x v hM

/-- The loss term of (2.2), uniformly for all hard potentials. -/
theorem envelope_loss_on_line_on (T : ℝ) (k : Kernel) (t : ℝ) (x v : Vel) :
    Integrable (lineLoss k t x v)
      ((volume : Measure Vel).prod (volume.restrict (Icc 0 T))) ∧
    IntegrableOn (fun s => loss k (envelope k) s (flight t s x v) v)
      (Icc (0 : ℝ) T) ∧
    (∫ s in Icc (0 : ℝ) T, loss k (envelope k) s (flight t s x v) v) ≤
      Real.sqrt Real.pi * (16 * Real.pi) := by
  have he : {w : Vel | 1 ≤ bracket w} = univ := by
    refine eq_univ_of_forall fun w => ?_
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖w‖))
  have h := lineLoss_tail_on T k t x v (show (0 : ℝ) < 1 from zero_lt_one)
  rw [he, Measure.restrict_univ, div_one] at h
  exact h

/-- Specialisation of `envelope_loss_on_line_on` to `[0,2]`. -/
theorem envelope_loss_on_line (k : Kernel) (t : ℝ) (x v : Vel) :
    Integrable (lineLoss k t x v)
      ((volume : Measure Vel).prod (volume.restrict (Icc 0 2))) ∧
    IntegrableOn (fun s => loss k (envelope k) s (flight t s x v) v)
      (Icc (0 : ℝ) 2) ∧
    (∫ s in Icc (0 : ℝ) 2, loss k (envelope k) s (flight t s x v) v) ≤
      Real.sqrt Real.pi * (16 * Real.pi) :=
  envelope_loss_on_line_on 2 k t x v

end BoltzmannBlowup
