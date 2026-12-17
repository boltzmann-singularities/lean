module

public import BoltzmannSoft.Plane.Conservation.Line
public import BoltzmannSoft.Plane.Conservation.Bounds

/-!
# Equality of the accumulated source moments

For the ball of (2.4), `eq:map`, the weighted gain and loss have equal
integrals over all free lines. The time set may be any subset of the
solution interval. We integrate over time before claiming finiteness
and omit the exceptional time 1 only in an almost-everywhere equality.
This provides the change of order needed in §2.2.
This extends the argument to the dimension-two remark.

Main declarations `integrable_of_equal_lintegral`, `GasBall.line_gain_of_loss` and
`GasBall.line_loss_of_gain`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannSoft.Plane

/-- The full quadratic loss term `f ν_f` of (1.1). -/
def quadraticLoss (k : Kernel) (f : Gas) : Gas := fun t x v => f t x v * loss k f t x v

variable {k : Kernel} {R : ℝ} {f W : Gas} {I : Set ℝ}

/-- The loss term on the ball is Borel on the full time-phase space. -/
theorem GasBall.quadraticLoss_measurable (hf : GasBall k R f) : BorelGas (quadraticLoss k f) := by
  have h₁ := hf.1
  have h₂ := hf.loss_measurable
  unfold BorelGas at h₁ h₂
  exact h₁.mul h₂

/-- The quadratic loss of a nonnegative gas is nonnegative. -/
theorem GasBall.quadraticLoss_nonneg (hf : GasBall k R f) (s : ℝ) (x v : Vel) :
    0 ≤ quadraticLoss k f s x v :=
  mul_nonneg (hf.nonneg _ _ _) (hf.loss_nonneg _ _ _)

/-- The quadratic loss is integrable along each characteristic on the full
time interval. The frequency is integrable and the density is bounded. -/
theorem GasBall.loss_product_integrable_solutionTimes (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun u => quadraticLoss k f u (flight t u x v) v) (solutionTimes k) := by
  have hm := hf.quadraticLoss_measurable
  unfold BorelGas at hm
  have hp := hm.comp (show Measurable (fun u : ℝ => (u,flight t u x v,v)) by
    unfold flight
    fun_prop)
  refine ((hf.loss_line_integrable_solutionTimes t x v).integrable.const_mul R).mono'
    hp.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (hf.quadraticLoss_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_right (hf.le_radius _ _ _) (hf.loss_nonneg _ _ _)

/-- The extended collision balance after accumulation on free lines.
This holds with no a priori weighted-integrability requirement. -/
theorem GasBall.line_balance (hf : GasBall k R f) (hW : TransportInvariant W) (hI : I ⊆ solutionTimes k) :
    (∫⁻ z, ENNReal.ofReal (lineMoment W I (gain k f f) z) ∂volume.prod volume) =
      ∫⁻ z, ENNReal.ofReal (lineMoment W I (quadraticLoss k f) z) ∂volume.prod volume := by
  rw [lintegral_lineMoment hW I hf.gain_measurable hf.gain_nonneg
        (fun x v => (hf.gain_line_integrable_solutionTimes 0 x v).mono_set hI),
      lintegral_lineMoment hW I hf.quadraticLoss_measurable hf.quadraticLoss_nonneg
        (fun x v => (hf.loss_product_integrable_solutionTimes 0 x v).mono_set hI)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with s hs
  refine lintegral_congr fun x => ?_
  have mh := hf.1
  have mw := hW.measurable
  unfold BorelGas at mh mw
  have mx : Measurable (fun v : Vel => (s,x,v)) := by fun_prop
  exact collision_balance k f s x (W s x) (mh.comp mx) (hf.nonneg s x)
    (mw.comp mx) (hW.nonneg s x) (hW.invariant s x)
    (hf.gain_integrable hs x) (hf.loss_integrable hs x)

/-- Equal nonnegative extended integrals transfer absolute integrability
and give equality of ordinary integrals. -/
theorem integrable_of_equal_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g h : X → ℝ} (hm : Measurable g) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (he : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) = ∫⁻ x, ENNReal.ofReal (h x) ∂μ)
    (hi : Integrable h μ) :
    Integrable g μ ∧ (∫ x, g x ∂μ) = ∫ x, h x ∂μ := by
  have hn : 0 ≤ᵐ[μ] g := ae_of_all _ hg
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hh)] at he
  have hj : Integrable g μ := (lintegral_ofReal_ne_top_iff_integrable
    hm.aestronglyMeasurable hn).mp (by rw [he]; exact ENNReal.ofReal_ne_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hj hn,
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg) (integral_nonneg hh)] at he
  exact ⟨hj,he⟩

/-- Finiteness of the integrated loss controls the integrated gain,
as used at each Picard step. -/
theorem GasBall.line_gain_of_loss (hf : GasBall k R f) (hW : TransportInvariant W) (hI : I ⊆ solutionTimes k)
    (hi : Integrable (lineMoment W I (quadraticLoss k f)) (volume.prod volume)) :
    Integrable (lineMoment W I (gain k f f)) (volume.prod volume) ∧
    (∫ z, lineMoment W I (gain k f f) z ∂volume.prod volume) =
      ∫ z, lineMoment W I (quadraticLoss k f) z ∂volume.prod volume :=
  integrable_of_equal_lintegral (lineMoment_measurable hW I hf.gain_measurable)
    (lineMoment_nonneg hW I hf.gain_nonneg)
    (lineMoment_nonneg hW I hf.quadraticLoss_nonneg) (hf.line_balance hW hI) hi

/-- Conversely, finiteness of the integrated gain controls the
integrated loss, as needed after passing to the fixed point. -/
theorem GasBall.line_loss_of_gain (hf : GasBall k R f) (hW : TransportInvariant W) (hI : I ⊆ solutionTimes k)
    (hi : Integrable (lineMoment W I (gain k f f)) (volume.prod volume)) :
    Integrable (lineMoment W I (quadraticLoss k f)) (volume.prod volume) ∧
    (∫ z, lineMoment W I (quadraticLoss k f) z ∂volume.prod volume) =
      ∫ z, lineMoment W I (gain k f f) z ∂volume.prod volume :=
  integrable_of_equal_lintegral (lineMoment_measurable hW I hf.quadraticLoss_measurable)
    (lineMoment_nonneg hW I hf.quadraticLoss_nonneg)
    (lineMoment_nonneg hW I hf.gain_nonneg) (hf.line_balance hW hI).symm hi

end BoltzmannSoft.Plane
