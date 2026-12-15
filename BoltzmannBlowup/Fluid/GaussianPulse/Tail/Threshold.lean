module

public import BoltzmannBlowup.Fluid.GaussianPulse.Tail.Maximum
public import BoltzmannBlowup.Fluid.GaussianPulse.Tail.Critical
public import BoltzmannBlowup.Fluid.Conclusion.Peak

/-!
# The exact threshold for moments of the spatial maximum

In velocity dimension three, the pointwise threshold q corresponds
to the strict integral threshold m < q−3. The estimate at the incoming
position already forces divergence at equality. In particular the
first moment after `eq:data` diverges for either choice of d.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Bornology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Tail

open Pulse Lift

variable {ε T t q m : ℝ} {f : Vel → Vel → ℝ}

/-- A pointwise lower bound of order q produces a critical lower bound
on the weighted incoming line as soon as m ≥ q−3. -/
theorem critical_ray (h : VelocityTail.Sharp ε T t q f) (hm : q-3 ≤ m) :
    ∃ c > (0:ℝ), ∀ᶠ v in cobounded Vel,
      c * bracket v ^ (-(3:ℝ)) ≤ bracket v ^ m * f (VelocityTail.ray ε T t v) v := by
  obtain ⟨c,hc,hc'⟩ := h.lower
  refine ⟨c,hc,?_⟩
  filter_upwards [hc'] with v hv
  have hb := bracket_pos v
  have he := Real.rpow_le_rpow_of_exponent_le (one_le_bracket v)
    (by linarith only [hm] : -(3:ℝ) ≤ m-q)
  refine (mul_le_mul_of_nonneg_left he hc.le).trans ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hb.le (m-q))).trans_eq
    (by rw [← mul_assoc,← Real.rpow_add hb,sub_add_cancel])

/-- The first-moment definition agrees with the general weighted maximum. -/
theorem peak_eq (f : Vel → Vel → ℝ) :
    peakMoment f = ∫⁻ v, peakValue 1 f v := by
  simp only [peakMoment,peakValue,Real.rpow_one]

/-- The upper and lower velocity estimates decide every real bracket
moment of the spatial maximum. At equality the integral diverges. -/
theorem peak_finite_iff (h : VelocityTail.Sharp ε T t q f) (m : ℝ) :
    (∫⁻ v, peakValue m f v) ≠ ⊤ ↔ m < q-3 := by
  constructor
  · intro hi
    by_contra! hm
    obtain ⟨c,hc,hc'⟩ := critical_ray h hm
    refine hi (diverges_of_critical hc ?_)
    filter_upwards [hc'] with v hv
    exact le_iSup_of_le (VelocityTail.ray ε T t v)
      (ENNReal.ofReal_le_ofReal (hv.trans (mul_le_mul_of_nonneg_left
        (le_abs_self _) (Real.rpow_nonneg (bracket_pos v).le _))))
  · intro hm
    obtain ⟨C,hC,hC'⟩ := h.upper
    have hi := (integrable_power (by linarith only [hm] : 3 < q-m)).const_mul C
    have he : (∫⁻ v, ENNReal.ofReal (C * bracket v ^ (-(q-m)))) ≠ ⊤ :=
      (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
        (.of_forall fun v => mul_nonneg hC.le (Real.rpow_nonneg (bracket_pos v).le _))).mpr hi
    refine ne_top_of_le_ne_top he (lintegral_mono fun v => iSup_le fun x =>
      ENNReal.ofReal_le_ofReal ?_)
    have hx := mul_le_mul_of_nonneg_left (hC' x v)
      (Real.rpow_nonneg (bracket_pos v).le (-(q-m)))
    rwa [← mul_assoc,← Real.rpow_add (bracket_pos _),show -(q-m)+q = m by ring,mul_comm _ C] at hx

/-- The zeroth and higher natural moments with positive dyadic growth
already diverge on the incoming ray. The weight here is the power of ‖v‖. -/
theorem infinite_ray (h : VelocityTail.Sharp ε T t q f) {j : ℕ} (hj : q-3 ≤ (j:ℝ)) :
    (∫⁻ v, ENNReal.ofReal (‖v‖^j * f (VelocityTail.ray ε T t v) v)) = ⊤ := by
  obtain ⟨c,hc,hc'⟩ := critical_ray h hj
  refine diverges_of_critical (show 0 < ((1:ℝ)/2)^j * c by positivity) ?_
  filter_upwards [hc',eventually_cobounded_le_norm 1] with v hv hn
  have hp := bracket_pos v
  have hf : 0 ≤ f (VelocityTail.ray ε T t v) v :=
    nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ c * bracket v ^ (-(3:ℝ))).trans hv)
      (Real.rpow_pos_of_pos hp _)
  rw [Real.rpow_natCast] at hv
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ((1:ℝ)/2)^j)).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith only [hn,bracket_le v]) _) hf

/-- The statement about the first moment is automatic at any sharp
pointwise exponent at most four. -/
theorem peak_top (h : VelocityTail.Sharp ε T t q f) (hq : q ≤ 4) : peakMoment f = ⊤ := by
  rw [peak_eq]
  exact not_ne_iff.mp fun hn => (by linarith only [hq] : q-3 ≤ 1).not_gt
    ((peak_finite_iff h 1).mp hn)

end BoltzmannBlowup.Fluid.GaussianPulse.Tail
