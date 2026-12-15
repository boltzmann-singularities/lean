module

public import BoltzmannBlowup.Fluid.LerayEntropy.Basic
public import BoltzmannBlowup.Fluid.Renormalized.FatouPair

/-!
# Square-root inequalities for entropy and its production

For the estimates of GSR Proposition 2.3 in Remark 4,
`sec:conclude`, `sqrt_entropy` and `sqrt_production` recover the
precise constants including vacuum. The argument for production uses
the logarithmic mean of the two square roots.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Renormalized

variable {a b : ℝ}

/-- The logarithmic mean lies below the arithmetic mean. -/
theorem mean_log (hb : 0 < b) (h : b ≤ a) :
    2*(a-b) ≤ (a+b) * (Real.log a - Real.log b) := by
  let g (x : ℝ) := (x+b) * (Real.log x - Real.log b) - 2*(x-b)
  let d (x : ℝ) := (Real.log x - Real.log b) + (x+b)*x⁻¹ - 2
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt g (d x) x := by
    have h₁ := (hasDerivAt_id' x).add_const b
    have h₂ := (Real.hasDerivAt_log hx.ne').sub_const (Real.log b)
    have h₃ := ((hasDerivAt_id' x).sub_const b).const_mul 2
    simpa only [one_mul,mul_one,g,d] using! (h₁.mul h₂).sub h₃
  have hp (x : ℝ) (hx : 0 < x) : 0 ≤ d x := by
    have hl := Real.log_le_sub_one_of_pos (div_pos hb hx)
    rw [Real.log_div hb.ne' hx.ne',div_eq_mul_inv] at hl
    unfold d
    linarith only [hl,mul_inv_cancel₀ hx.ne']
  have hm : MonotoneOn g (Ici b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Ici _)
      (fun x hx => (hd x (hb.trans_le hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (hb.trans_le (interior_subset hx))).hasDerivWithinAt)
      (fun x hx => hp x (hb.trans_le (interior_subset hx)))
  have he := hm (show b ∈ Ici b from le_rfl) (mem_Ici.mpr h) h
  simpa [g,sub_nonneg] using he

/-- The relative entropy bounds the square-root fluctuation with constant one. -/
theorem sqrt_entropy (v : Vel) (ha : 0 ≤ a) :
    (Real.sqrt a - sqrtM v)^2 ≤ entropyTerm v a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h,entropyTerm,sqrtM_sq]
  have hu := Real.sqrt_pos.mpr h
  have hv := sqrtM_pos v
  have hh := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hv hu)) hu.le
  rw [Real.log_div hv.ne' hu.ne',mul_sub _ (sqrtM v / Real.sqrt a),mul_div_cancel₀ _ hu.ne'] at hh
  have hw := mul_le_mul_of_nonneg_left hh hu.le
  rw [entropyTerm,Real.log_div h.ne' (M_pos v).ne']
  rw [show Real.log (sqrtM v) = _ from Real.log_sqrt (M_pos v).le, Real.log_sqrt h.le] at hw
  have he (r : ℝ) : Real.sqrt a ^ 2 * r = a * r := by rw [Real.sq_sqrt h.le]
  linarith only [hw,Real.sq_sqrt h.le,sqrtM_sq v,he (Real.log a),he (Real.log (M v))]

private theorem ordered (hb : 0 < b) (h : b ≤ a) :
    (Real.sqrt a - Real.sqrt b)^2 ≤ cost a b := by
  have ha := hb.trans_le h
  have hs := Real.sqrt_le_sqrt h
  have hm := mean_log (Real.sqrt_pos.mpr hb) hs
  rw [Real.log_sqrt ha.le,Real.log_sqrt hb.le] at hm
  have hh := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hs)
  rw [cost,Real.log_div ha.ne' hb.ne']
  have he (x r : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ 2 * r = x * r := by rw [Real.sq_sqrt hx]
  linarith only [hh,he a (Real.log a) ha.le,he a (Real.log b) ha.le,
    he b (Real.log a) hb.le,he b (Real.log b) hb.le]

/-- The difference of the two square roots is controlled in L² by
entropy production, with its precise factor one quarter. -/
theorem sqrt_production (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : a = 0 ↔ b = 0) :
    (Real.sqrt a - Real.sqrt b)^2 ≤ cost a b := by
  rcases ha.eq_or_lt with he | ha
  · have h := hf.mp he.symm
    simp [← he,h,cost]
  have hb' := lt_of_le_of_ne hb (fun h => ha.ne' (hf.mpr h.symm))
  rcases le_total b a with h | h
  · exact ordered hb' h
  · rw [cost_comm,sub_sq_comm]
    exact ordered ha h

end BoltzmannBlowup.Fluid.LerayEntropy
