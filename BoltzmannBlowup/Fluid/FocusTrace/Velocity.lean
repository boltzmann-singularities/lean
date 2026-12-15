module

public import BoltzmannBlowup.Fluid.FocusTrace.Cusp

/-!
# The error after subtracting the density loss at every velocity

For `eq:control` the spatial increment exponent q is strictly greater
than two. The same convolution estimate that bounds the gain at zero
gives a bound with decay of order q−1 at every velocity. This leaves
a uniform error in the partial time derivative, with the same weight,
after subtracting the density loss of `sec:conclude`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace BoltzmannBlowup.Fluid.FocusTrace

open Mild Gain Perturb

variable {ε T U B A t : ℝ} {F : Gas}

/-- Polynomial weight left after transport costs one power of the speed. -/
def speedWeight (v : Vel) : ℝ := bracket v ^ (decayQ-1)

/-- Positivity of the weight. -/
theorem speedWeight_pos (v : Vel) : 0 < speedWeight v :=
  Real.rpow_pos_of_pos (bracket_pos _) _

private theorem cancel_power (v : Vel) :
    speedWeight v * bracket v ^ (-decayQ) = (bracket v)⁻¹ := by
  rw [speedWeight,← Real.rpow_add (bracket_pos v),show decayQ-1 + -decayQ = -1 by ring,
    Real.rpow_neg_one]

/-- Uniform velocity decay of the solution after multiplication by the
weight of the transport derivative. -/
theorem solution_tail (hf : Solution ε T U B F) (hB : 0 ≤ B)
    (ht : t ∈ Icc 0 U) (x v : Vel) :
    |speedWeight v * F t x v| ≤ (2*B) * (bracket v)⁻¹ := by
  have h := (hf.bound t ht x v).trans (mul_le_mul_of_nonneg_left
    ((envelope_le_weight _ _ _ _ _).trans (weight_le _ _ _ _ _)) hB)
  rw [abs_mul,abs_of_pos (speedWeight_pos v),← cancel_power]
  exact (mul_le_mul_of_nonneg_left h (speedWeight_pos v).le).trans_eq (by ring)

private theorem gain_polynomial :
    ∃ C > (0:ℝ), ∀ v, Bound (fun u => bracket u ^ (-decayQ))
      (fun z => bracket z ^ (-decayQ)) v (C * bracket v ^ (1-decayQ)) := by
  obtain ⟨D,hD,hd⟩ := convolution_subcritical (j := decayQ) zero_le_one
    (by norm_num [decayQ]) (by norm_num [decayQ]) (by norm_num [decayQ])
  have hm : 1 < decayQ := by norm_num [decayQ]
  have h : Measurable (fun u => bracket u ^ (-decayQ)) := by unfold bracket; fun_prop
  have h₁ := sub_pos.mpr hm
  refine ⟨2 * (4 ^ decayQ * (2 / (decayQ-1) * D)),by positivity,fun v => ?_⟩
  have he := ordered_polynomial_of_convolution hm h (hd v)
  have hv := bracket_pos v
  have hu := decay_le_one (by norm_num [decayQ] : 0 ≤ decayQ-2) v
  rw [show -(decayQ-2) = -1+(3-decayQ) by ring] at hu
  have hz := mul_le_of_le_one_right hD.le hu
  have he' := he.enlarge (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hz (by positivity)) (by positivity))
  exact (Bound.of_ordered he' he' h h).enlarge (le_of_eq (by ring))

/-- The gain remains bounded up to the focusing slice, including the
polynomial weight of order q−1, even on the concentrating branch. -/
theorem gain_bound (hf : Solution ε T U B F) (hB : 0 ≤ B) :
    ∃ C > (0:ℝ), ∀ t ∈ Icc 0 U, ∀ x v, |speedWeight v * Qplus (F t x) (F t x) v| ≤ C := by
  obtain ⟨C,hC,h⟩ := gain_polynomial
  refine ⟨2*B*(2*B)*C+1,by positivity,fun t ht x v => ?_⟩
  have hh (w) : |F t x w| ≤ (2*B) * bracket w ^ (-decayQ) :=
    (hf.bound t ht x w).trans ((mul_le_mul_of_nonneg_left
      ((envelope_le_weight _ _ _ _ _).trans (weight_le _ _ _ _ _)) hB).trans_eq (by ring))
  have he := ((h v).dom (by positivity) (by positivity) hh hh).abs_le
  rw [abs_mul,abs_of_pos (speedWeight_pos v)]
  refine (mul_le_mul_of_nonneg_left he (speedWeight_pos _).le).trans ?_
  rw [speedWeight,show 1-decayQ = -(decayQ-1) by ring,Real.rpow_neg (bracket_pos v).le]
  have hp := Real.rpow_pos_of_pos (bracket_pos v) (decayQ-1)
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right zero_le_one)
  field_simp

private theorem along_increment (hε : 0 < ε) (h : SpatialBound ε T U B A F)
    {s : ℝ} (hs : s ∈ Icc 0 U) (t : ℝ) (x v : Vel) :
    speedWeight v * |F s x v - F s (freeX ε (s-t) x v) v| ≤ 4*A/ε * ‖s-t‖ := by
  have hi := h.inc s hs x (freeX ε (s-t) x v)
  have hb := (hi.diff v).trans (mul_le_mul_of_nonneg_left
    (add_le_add (weight_le _ _ _ _ _) (weight_le _ _ _ _ _)) hi.factor)
  rw [freeX,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hε] at hb
  refine (mul_le_mul_of_nonneg_left hb (speedWeight_pos _).le).trans ?_
  rw [Real.norm_eq_abs]
  have ha := h.pos.trans_le h.ge
  have hv : ‖v‖ * (bracket v)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (bracket_pos _)]
    exact Pulse.norm_le_bracket v
  rw [← cancel_power] at hv
  exact (le_of_eq (by ring)).trans (mul_le_of_le_one_right
    (by positivity : 0 ≤ 4*A/ε * |s-t|) hv)

/-- Classical differentiability in time at every phase point before T. -/
theorem time_differentiable (h : ClassicalSolution ε T F) (ht : t ∈ Ioo 0 T) (x v : Vel) :
    DifferentiableAt ℝ (fun s => F s x v) t := by
  have hh : DifferentiableOn ℝ (fun s => F s x v) (Ico 0 T) :=
    (h.joint.differentiableOn (by norm_num)).comp
      (f := fun s : ℝ => (s,x,v)) (by fun_prop) (fun _ hs => ⟨hs,trivial⟩)
  exact hh.differentiableAt (Ico_mem_nhds ht.1 ht.2)

private theorem shifted_derivative (hε : 0 < ε) (hU : T ≤ U)
    (hf : Solution ε T U B F) (h : SpatialBound ε T U B A F)
    (he : ClassicalSolution ε T F) (ht : t ∈ Ioo 0 T) (x v : Vel) :
    |speedWeight v * (deriv (fun s => F s x v) t -
      (ε^2)⁻¹ * Q (F t x) (F t x) v)| ≤ 4*A/ε := by
  have hd : HasDerivAt (fun s => F s (freeX ε (s-t) x v) v)
      ((ε^2)⁻¹ * Q (F t x) (F t x) v) t := by
    have hh := (hf.flow t ⟨ht.1.le,ht.2.le.trans hU⟩ ht.2.ne (freeX ε (-t) x v) v).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hU))
    simpa only [freeX_add,add_neg_cancel,freeX_zero,sub_eq_add_neg] using hh
  have hsub := ((time_differentiable he ht x v).hasDerivAt.sub hd).const_mul (speedWeight v)
  have ha := h.pos.trans_le h.ge
  rw [← hsub.deriv,← Real.norm_eq_abs]
  refine norm_deriv_le_of_lip' (by positivity) ?_
  filter_upwards [Icc_mem_nhds ht.1 (ht.2.trans_le hU)] with s hs
  simp only [Pi.sub_apply,sub_self,freeX_zero,mul_zero,sub_zero,Real.norm_eq_abs,
    abs_mul,abs_of_pos (speedWeight_pos _)]
  simpa only [Real.norm_eq_abs] using along_increment hε h hs t x v

/-- A time-independent bound on the difference between the negative
partial time derivative and the scaled density loss at every phase point. -/
theorem partial_estimate (hε : 0 < ε) (hU : T ≤ U)
    (hf : Solution ε T U B F) (h : SpatialBound ε T U B A F)
    (he : ClassicalSolution ε T F) :
    ∃ C > (0:ℝ), ∀ t ∈ Ioo 0 T, ∀ x v,
      speedWeight v * |-deriv (fun s => F s x v) t - F t x v / ε^2 * rho F t x| ≤ C := by
  obtain ⟨C,hC,hb⟩ := gain_bound hf h.pos.le
  have ha := h.pos.trans_le h.ge
  refine ⟨4*A/ε+(ε^2)⁻¹*C,by positivity,fun t ht x v => ?_⟩
  have hd := shifted_derivative hε hU hf h he ht x v
  rw [Q_self] at hd
  have hg := hb t ⟨ht.1.le,ht.2.le.trans hU⟩ x v
  rw [← abs_of_pos (speedWeight_pos v),← abs_mul,abs_le]
  unfold rho
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hg).1 (by positivity : 0 ≤ (ε^2)⁻¹)
  have hh' := mul_le_mul_of_nonneg_left (abs_le.mp hg).2 (by positivity : 0 ≤ (ε^2)⁻¹)
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,hh,hh']

end BoltzmannBlowup.Fluid.FocusTrace
